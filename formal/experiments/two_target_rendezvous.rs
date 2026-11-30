//! Independent bounded storage/protocol experiment, not a Lean backend refinement.
//! Two real workers move heap-free authority; one VM owns all logical roots.
use std::sync::{Arc, Mutex, mpsc};
use std::thread::{self, JoinHandle, ThreadId};
use std::time::Duration;

type Cell = usize;
const CHECK_PEER_BUSY: bool = true;
const CHECK_REQUEST_ID: bool = true;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Handle(u32, u32);
const HANDLES: [Handle; 2] = [Handle(17, 4), Handle(23, 9)];

#[derive(Debug)]
enum Value {
    Text(Arc<str>),
    Strong(Handle),
    Weak(Handle),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Request {
    id: u64,
    target: usize,
    handle: Handle,
    ticket: u64,
    owner: usize,
    peer: usize,
    pc: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    Starting,
    Running,
    Waiting(Request),
    Answered(Request),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReturnSite {
    Guest,
    Peer(Request),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stage {
    NeedsPop,
    AwaitingChild,
    AfterPop,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Work(Request, Stage);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ticket {
    id: u64,
    task: usize,
    argument: Cell,
}

#[derive(Debug)]
struct Control {
    target: usize,
    ticket: u64,
    pc: usize,
    phase: Phase,
    invocation: Option<Cell>,
    arguments: Vec<Cell>,
    observed: Option<Cell>,
    return_to: ReturnSite,
}

// Not Clone or Copy. Transport contains no arena, roots or saved heap frontier.
#[derive(Debug)]
struct Token {
    task: usize,
    target: usize,
    ticket: u64,
}

#[derive(Clone, Copy, Debug)]
struct Frame {
    index: usize,
    saved: Cell,
}

#[derive(Debug, Default)]
struct Task {
    view: Vec<Cell>,
    frames: Vec<Frame>,
    retained: Vec<Cell>,
    control: Option<Control>,
    observer: Option<Cell>,
    work: Option<Work>,
}

#[derive(Debug)]
struct Row {
    owners: usize,
    live: bool,
    canonical: Option<Vec<Cell>>,
    active: Option<Ticket>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Event {
    Dispatch(usize, u64),
    Return(usize, u64),
    Reply(u64),
    Resume(u64, u64),
}

#[derive(Debug)]
struct Vm {
    cells: Vec<Option<Value>>,
    holders: Vec<usize>,
    rows: [Row; 2],
    tasks: [Task; 2],
    readonly: Vec<Cell>,
    selected: usize,
    next_ticket: u64,
    next_request: u64,
    dispatched: Vec<u64>,
    returned: Vec<(usize, u64, usize)>,
    events: Vec<Event>,
    shared: Cell,
    shared_child: Cell,
    cow_cells: [Cell; 2],
    peak_guards: usize,
}

#[derive(Debug, PartialEq, Eq)]
struct Fingerprint {
    selected: usize,
    controls: [String; 2],
    work: [Option<Work>; 2],
    events: Vec<Event>,
    next_ticket: u64,
    next_request: u64,
}

#[derive(Debug)]
struct ViewObservation {
    task: usize,
    local: Arc<str>,
    shared: Arc<str>,
    ticket: u64,
    pc: usize,
    frontier: u64,
}

impl Vm {
    fn new() -> Self {
        let mut vm = Self {
            cells: vec![],
            holders: vec![],
            rows: std::array::from_fn(|_| Row {
                owners: 0,
                live: true,
                canonical: None,
                active: None,
            }),
            tasks: std::array::from_fn(|_| Task::default()),
            readonly: vec![],
            selected: 0,
            next_ticket: 0,
            next_request: 0,
            dispatched: vec![],
            returned: vec![],
            events: vec![],
            shared: 0,
            shared_child: 0,
            cow_cells: [0; 2],
            peak_guards: 0,
        };
        let base_a = vm.allocate(Value::Text(Arc::from("base-A")), 1);
        let base_b = vm.allocate(Value::Text(Arc::from("base-B")), 1);
        vm.shared = vm.allocate(Value::Text(Arc::from("shared-before")), 2);
        let weak_a = vm.allocate(Value::Weak(HANDLES[0]), 1);
        let a = vm.allocate(Value::Strong(HANDLES[0]), 1);
        let b = vm.allocate(Value::Strong(HANDLES[1]), 1);
        let ca = vm.allocate(Value::Text(Arc::from("canonical-A")), 1);
        let cb = vm.allocate(Value::Text(Arc::from("canonical-B")), 1);
        vm.shared_child = vm.allocate(Value::Text(Arc::from("canonical-shared")), 2);
        vm.rows[0].canonical = Some(vec![ca, vm.shared_child]);
        vm.rows[1].canonical = Some(vec![cb, vm.shared_child]);
        vm.tasks[0].view = vec![base_a, vm.shared, a];
        vm.tasks[1].view = vec![base_b, vm.shared, weak_a, b];
        let backing: Arc<str> = Arc::from("copy-on-write payload ".repeat(4096));
        vm.cow_cells = [
            vm.allocate(Value::Text(Arc::clone(&backing)), 1),
            vm.allocate(Value::Text(backing), 1),
        ];
        for task in 0..2 {
            vm.tasks[task].retained.push(vm.cow_cells[task]);
        }
        vm.validate();
        vm
    }

    fn target(handle: Handle) -> usize {
        HANDLES
            .iter()
            .position(|h| *h == handle)
            .expect("unknown full handle")
    }

    fn allocate(&mut self, value: Value, holders: usize) -> Cell {
        assert!(holders > 0);
        if let Value::Strong(handle) = value {
            self.rows[Self::target(handle)].owners += 1;
        }
        let cell = self.cells.len();
        self.cells.push(Some(value));
        self.holders.push(holders);
        cell
    }

    fn text(&self, cell: Cell) -> &Arc<str> {
        match self.cells[cell].as_ref() {
            Some(Value::Text(text)) => text,
            _ => panic!("not a text scalar"),
        }
    }

    fn weak_alive(&self, handle: Handle) -> bool {
        HANDLES
            .iter()
            .position(|h| *h == handle)
            .is_some_and(|t| self.rows[t].live)
    }

    fn scalar_weak_alive(&self, cell: Cell) -> bool {
        matches!(self.cells[cell], Some(Value::Weak(handle)) if self.weak_alive(handle))
    }

    fn authorize(&self, token: &Token) -> bool {
        let Some(control) = &self.tasks[token.task].control else {
            return false;
        };
        let Some(ticket) = self.rows[token.target].active else {
            return false;
        };
        control.target == token.target
            && control.ticket == token.ticket
            && ticket.id == token.ticket
            && ticket.task == token.task
            && control.invocation == Some(ticket.argument)
            && matches!(self.cells[ticket.argument], Some(Value::Strong(h)) if h == HANDLES[token.target])
            && self.readonly.contains(&ticket.argument)
    }

    fn enter(&mut self, task: usize, target: usize, site: ReturnSite) -> Token {
        assert_eq!(self.selected, task);
        assert!(self.tasks[task].control.is_none());
        assert!(self.rows[target].active.is_none());
        assert!(self.rows[target].live);
        let argument = self.allocate(Value::Strong(HANDLES[target]), 2);
        let ticket = self.next_ticket;
        self.next_ticket += 1;
        self.rows[target].active = Some(Ticket {
            id: ticket,
            task,
            argument,
        });
        self.tasks[task].control = Some(Control {
            target,
            ticket,
            pc: 0,
            phase: Phase::Starting,
            invocation: Some(argument),
            arguments: vec![argument],
            observed: self.tasks[task].observer,
            return_to: site,
        });
        self.readonly.push(argument);
        self.dispatched.push(ticket);
        self.events.push(Event::Dispatch(target, ticket));
        self.peak_guards = self
            .peak_guards
            .max(self.rows.iter().filter(|r| r.active.is_some()).count());
        Token {
            task,
            target,
            ticket,
        }
    }

    // Internal release debt cannot yield; the whole command publishes under one lock.
    fn release(&mut self, cell: Cell, task: usize, site: ReturnSite) -> Option<Token> {
        assert!(self.holders[cell] > 0);
        self.holders[cell] -= 1;
        if self.holders[cell] != 0 {
            return None;
        }
        let value = self.cells[cell].take().expect("occupied held scalar");
        if let Value::Strong(handle) = value {
            let target = Self::target(handle);
            assert!(self.rows[target].owners > 0);
            self.rows[target].owners -= 1;
            if self.rows[target].owners == 0 && self.rows[target].active.is_none() {
                return Some(self.enter(task, target, site));
            }
        }
        None
    }

    fn matching_wait(&self, request: Request) -> bool {
        self.tasks[request.owner].control.as_ref().is_some_and(|c| {
            c.phase == Phase::Waiting(request)
                && c.target == request.target
                && c.ticket == request.ticket
                && c.pc == request.pc
                && request.handle == HANDLES[request.target]
                && self.rows[request.target]
                    .active
                    .is_some_and(|t| t.id == request.ticket && t.task == request.owner)
        })
    }

    fn select_idle(&mut self, task: usize) {
        for candidate in [self.selected, task] {
            assert!(
                self.tasks[candidate].control.is_none() && self.tasks[candidate].work.is_none()
            );
        }
        self.selected = task;
    }

    fn localize(&mut self, task: usize, index: usize, text: &str) {
        assert_eq!(self.selected, task);
        assert!(self.tasks[task].control.is_none() && self.tasks[task].work.is_none());
        let saved = self.tasks[task].view[index];
        let replacement = self.allocate(Value::Text(Arc::from(text)), 1);
        self.tasks[task].frames.push(Frame { index, saved });
        self.tasks[task].view[index] = replacement;
    }

    fn restore(&mut self, task: usize) {
        assert_eq!(self.selected, task);
        assert!(self.tasks[task].control.is_none() && self.tasks[task].work.is_none());
        let frame = self.tasks[task].frames.pop().expect("actual saved local");
        let displaced = if frame.index == self.tasks[task].view.len() {
            self.tasks[task].view.push(frame.saved);
            None
        } else {
            Some(std::mem::replace(
                &mut self.tasks[task].view[frame.index],
                frame.saved,
            ))
        };
        if let Some(cell) = displaced {
            assert!(self.release(cell, task, ReturnSite::Guest).is_none());
        }
    }

    fn guest_pop(&mut self, task: usize) -> Option<Token> {
        assert_eq!(self.selected, task, "guest pop cannot steal selection");
        assert!(self.tasks[task].control.is_none() && self.tasks[task].work.is_none());
        let cell = self.tasks[task].view.pop().expect("actual position");
        self.release(cell, task, ReturnSite::Guest)
    }

    fn peer_pop(&mut self, request: Request) -> Option<Token> {
        assert_eq!(self.selected, request.peer);
        assert!(self.matching_wait(request));
        assert!(self.tasks[request.peer].control.is_none());
        assert_eq!(
            self.tasks[request.peer].work,
            Some(Work(request, Stage::NeedsPop))
        );
        let cell = self.tasks[request.peer]
            .view
            .pop()
            .expect("actual peer position");
        self.tasks[request.peer].work = Some(Work(request, Stage::AwaitingChild));
        let child = self.release(cell, request.peer, ReturnSite::Peer(request));
        if child.is_none() {
            self.tasks[request.peer].work = Some(Work(request, Stage::AfterPop));
        }
        child
    }

    fn reply(&mut self, request: Request, text: &str) {
        assert_eq!(self.selected, request.peer);
        assert!(self.tasks[request.peer].control.is_none() && self.matching_wait(request));
        assert_eq!(
            self.tasks[request.peer].work,
            Some(Work(request, Stage::AfterPop))
        );
        let cell = self.tasks[request.peer].view[1];
        assert!(!self.readonly.contains(&cell));
        assert!(!matches!(self.cells[cell], Some(Value::Strong(_)) | None));
        self.cells[cell] = Some(Value::Text(Arc::from(text)));
        self.tasks[request.peer].work = None;
        self.tasks[request.owner].control.as_mut().unwrap().phase = Phase::Answered(request);
        self.events.push(Event::Reply(request.id));
    }

    fn ack_matches(expected: Request, received: Request) -> bool {
        expected.target == received.target
            && expected.handle == received.handle
            && expected.ticket == received.ticket
            && expected.owner == received.owner
            && expected.peer == received.peer
            && expected.pc == received.pc
            && (!CHECK_REQUEST_ID || expected.id == received.id)
    }

    fn resume(&mut self, token: Token, ack: Request) -> Outcome {
        if !self.authorize(&token) {
            return Outcome::Rejected(token, "stale-token");
        }
        let phase = self.tasks[token.task].control.as_ref().unwrap().phase;
        let Phase::Answered(expected) = phase else {
            return Outcome::Rejected(token, "not-answered");
        };
        if !Self::ack_matches(expected, ack) {
            return Outcome::Rejected(token, "obsolete-ack");
        }
        if self.selected != expected.peer
            || self.tasks[expected.peer].work.is_some()
            || (CHECK_PEER_BUSY && self.tasks[expected.peer].control.is_some())
        {
            return Outcome::Rejected(token, "busy-peer");
        }
        self.tasks[token.task].control.as_mut().unwrap().phase = Phase::Running;
        self.selected = token.task;
        self.events
            .push(Event::Resume(expected.id, self.next_ticket));
        Outcome::Continue(token)
    }

    fn run(&mut self, token: Token, instruction: Instruction) -> Outcome {
        if !self.authorize(&token) {
            return Outcome::Rejected(token, "stale-token");
        }
        assert_eq!(self.selected, token.task);
        let task = token.task;
        match instruction {
            Instruction::Start => {
                let control = self.tasks[task].control.as_mut().unwrap();
                assert_eq!(control.phase, Phase::Starting);
                control.phase = Phase::Running;
                Outcome::Continue(token)
            }
            Instruction::Observe => {
                let control = self.tasks[task].control.as_mut().unwrap();
                assert_eq!((control.phase, control.pc), (Phase::Running, 0));
                let cell = control.arguments[0];
                assert!(self.cells[cell].is_some());
                control.observed = Some(cell);
                control.pc = 1;
                self.tasks[task].observer = Some(cell);
                Outcome::Continue(token)
            }
            Instruction::Request(peer) => {
                assert_ne!(task, peer);
                assert!(self.tasks[peer].control.is_none() && self.tasks[peer].work.is_none());
                let control = self.tasks[task].control.as_mut().unwrap();
                assert_eq!((control.phase, control.pc), (Phase::Running, 1));
                let request = Request {
                    id: self.next_request,
                    target: token.target,
                    handle: HANDLES[token.target],
                    ticket: token.ticket,
                    owner: task,
                    peer,
                    pc: control.pc,
                };
                self.next_request += 1;
                control.phase = Phase::Waiting(request);
                self.tasks[peer].work = Some(Work(request, Stage::NeedsPop));
                self.selected = peer;
                Outcome::Parked(token, request)
            }
            Instruction::Clear => {
                let control = self.tasks[task].control.as_mut().unwrap();
                assert_eq!((control.phase, control.pc), (Phase::Running, 1));
                let cell = control.arguments.pop().unwrap();
                assert!(control.arguments.is_empty());
                control.pc = 2;
                let site = control.return_to;
                assert!(self.release(cell, task, site).is_none());
                Outcome::Continue(token)
            }
            Instruction::Finish => {
                let control = self.tasks[task].control.take().unwrap();
                assert_eq!((control.phase, control.pc), (Phase::Running, 2));
                assert!(control.arguments.is_empty());
                assert!(
                    self.release(control.invocation.unwrap(), task, control.return_to)
                        .is_none()
                );
                if self.rows[token.target].owners == 0 {
                    let children = self.rows[token.target].canonical.take().unwrap();
                    for cell in children {
                        assert!(!matches!(self.cells[cell], Some(Value::Strong(_))));
                        assert!(self.release(cell, task, control.return_to).is_none());
                    }
                    self.rows[token.target].live = false;
                }
                self.rows[token.target].active = None;
                match control.return_to {
                    ReturnSite::Guest => assert!(self.tasks[task].work.is_none()),
                    ReturnSite::Peer(request) => {
                        assert!(self.matching_wait(request));
                        assert_eq!(request.peer, task);
                        assert_eq!(
                            self.tasks[task].work,
                            Some(Work(request, Stage::AwaitingChild))
                        );
                        self.tasks[task].work = Some(Work(request, Stage::AfterPop));
                    }
                }
                self.returned.push((token.target, token.ticket, task));
                self.events.push(Event::Return(token.target, token.ticket));
                Outcome::Unit
            }
        }
    }

    fn fingerprint(&self) -> Fingerprint {
        Fingerprint {
            selected: self.selected,
            controls: std::array::from_fn(|t| format!("{:?}", self.tasks[t].control)),
            work: std::array::from_fn(|t| self.tasks[t].work),
            events: self.events.clone(),
            next_ticket: self.next_ticket,
            next_request: self.next_request,
        }
    }

    fn observe_selected_view(&self) -> ViewObservation {
        let task = &self.tasks[self.selected];
        let control = task.control.as_ref().expect("actual selected callback");
        ViewObservation {
            task: self.selected,
            local: Arc::clone(self.text(task.view[0])),
            shared: Arc::clone(self.text(task.view[1])),
            ticket: control.ticket,
            pc: control.pc,
            frontier: self.next_ticket,
        }
    }

    // Specification/diagnostic census only. Operational releases use maintained counts.
    fn validate(&self) {
        let mut counted = vec![0usize; self.cells.len()];
        for row in &self.rows {
            if let Some(children) = &row.canonical {
                for &cell in children {
                    counted[cell] += 1;
                }
            }
        }
        for (task, state) in self.tasks.iter().enumerate() {
            for &cell in state.view.iter().chain(&state.retained) {
                counted[cell] += 1;
            }
            for frame in &state.frames {
                counted[frame.saved] += 1;
            }
            if let Some(observer) = state.observer {
                assert!(observer < self.cells.len());
            }
            if let Some(control) = &state.control {
                counted[control.invocation.unwrap()] += 1;
                for &cell in &control.arguments {
                    counted[cell] += 1;
                }
                assert_eq!(control.observed, state.observer);
                assert!(control.pc <= 2);
                assert_eq!(
                    control.arguments,
                    if control.pc < 2 {
                        vec![control.invocation.unwrap()]
                    } else {
                        vec![]
                    }
                );
                assert!(self.authorize(&Token {
                    task,
                    target: control.target,
                    ticket: control.ticket
                }));
                match control.phase {
                    Phase::Starting | Phase::Running => {
                        assert_eq!(self.selected, task, "runnable task lost selection")
                    }
                    Phase::Waiting(request) => assert!(
                        state.work.is_none()
                            && self.tasks[request.peer]
                                .work
                                .is_some_and(|w| w.0 == request)
                    ),
                    Phase::Answered(request) => assert!(self.tasks[request.peer].work.is_none()),
                }
                match control.return_to {
                    ReturnSite::Guest => assert!(state.work.is_none()),
                    ReturnSite::Peer(request) => {
                        assert_eq!(state.work, Some(Work(request, Stage::AwaitingChild)))
                    }
                }
            }
            if let Some(Work(request, stage)) = state.work {
                assert_eq!(request.peer, task);
                assert!(self.matching_wait(request));
                match stage {
                    Stage::NeedsPop | Stage::AfterPop => assert!(state.control.is_none()),
                    Stage::AwaitingChild => {
                        let child = state.control.as_ref().unwrap();
                        assert_eq!(child.return_to, ReturnSite::Peer(request));
                        assert_ne!(child.target, request.target);
                    }
                }
            }
        }
        assert_eq!(counted, self.holders);
        for (cell, value) in self.cells.iter().enumerate() {
            assert_eq!(value.is_some(), self.holders[cell] > 0);
        }
        let mut inventory: Vec<u64> = self.returned.iter().map(|r| r.1).collect();
        for (target, row) in self.rows.iter().enumerate() {
            let owners = self
                .cells
                .iter()
                .filter(|v| matches!(v, Some(Value::Strong(h)) if *h == HANDLES[target]))
                .count();
            assert_eq!(row.owners, owners);
            assert_eq!(row.live, owners > 0 || row.active.is_some());
            assert_eq!(row.canonical.is_some(), row.live);
            if let Some(ticket) = row.active {
                inventory.push(ticket.id);
                let control = self.tasks[ticket.task].control.as_ref().unwrap();
                assert_eq!((control.target, control.ticket), (target, ticket.id));
            }
        }
        inventory.sort_unstable();
        assert!(inventory.windows(2).all(|w| w[0] != w[1]));
        let mut dispatched = self.dispatched.clone();
        dispatched.sort_unstable();
        assert!(dispatched.windows(2).all(|w| w[0] != w[1]));
        assert!(dispatched.iter().all(|t| *t < self.next_ticket));
        assert_eq!(inventory, dispatched);
    }

    fn execute(&mut self, command: Command) -> Outcome {
        let result = match command {
            Command::Run(token, instruction) => self.run(token, instruction),
            Command::GuestPop(task) => Outcome::Child(self.guest_pop(task)),
            Command::PeerPop(request) => Outcome::Child(self.peer_pop(request)),
            Command::Reply(request, text) => {
                self.reply(request, &text);
                Outcome::Ack(request)
            }
            Command::Resume(token, ack) => self.resume(token, ack),
            Command::Localize(task, index, text) => {
                self.localize(task, index, &text);
                Outcome::Unit
            }
            Command::Restore(task) => {
                self.restore(task);
                Outcome::Unit
            }
            Command::Select(task) => {
                self.select_idle(task);
                Outcome::Unit
            }
            Command::ObserveView => Outcome::Observed(self.observe_selected_view()),
            Command::Probe => Outcome::Unit,
            Command::Stop => unreachable!(),
        };
        self.validate();
        result
    }
}

#[derive(Clone, Copy, Debug)]
enum Instruction {
    Start,
    Observe,
    Request(usize),
    Clear,
    Finish,
}
#[derive(Debug)]
enum Command {
    Run(Token, Instruction),
    GuestPop(usize),
    PeerPop(Request),
    Reply(Request, String),
    Resume(Token, Request),
    Localize(usize, usize, String),
    Restore(usize),
    Select(usize),
    ObserveView,
    Probe,
    Stop,
}
#[derive(Debug)]
enum Outcome {
    Continue(Token),
    Parked(Token, Request),
    Child(Option<Token>),
    Ack(Request),
    Rejected(Token, &'static str),
    Observed(ViewObservation),
    Unit,
}
#[derive(Debug)]
struct Report {
    worker: usize,
    thread: ThreadId,
    outcome: Outcome,
}
struct Pool {
    heap: Arc<Mutex<Vm>>,
    senders: Vec<mpsc::Sender<Command>>,
    reports: mpsc::Receiver<Report>,
    workers: Vec<JoinHandle<()>>,
}
impl Pool {
    fn new() -> Self {
        let heap = Arc::new(Mutex::new(Vm::new()));
        let (reports, receiver) = mpsc::channel();
        let mut senders = vec![];
        let mut workers = vec![];
        for worker in 0..2 {
            let shared = Arc::clone(&heap);
            let reports = reports.clone();
            let (sender, commands) = mpsc::channel();
            senders.push(sender);
            workers.push(thread::spawn(move || {
                while let Ok(command) = commands.recv() {
                    if matches!(command, Command::Stop) {
                        break;
                    }
                    let outcome = { shared.lock().unwrap().execute(command) };
                    // The publication lock and every VM borrow ended before send.
                    reports
                        .send(Report {
                            worker,
                            thread: thread::current().id(),
                            outcome,
                        })
                        .unwrap();
                }
            }));
        }
        Self {
            heap,
            senders,
            reports: receiver,
            workers,
        }
    }
    fn send(&self, worker: usize, command: Command) -> Report {
        self.senders[worker].send(command).unwrap();
        let report = self
            .reports
            .recv_timeout(Duration::from_secs(10))
            .expect("worker stalled");
        assert_eq!(report.worker, worker);
        report
    }
    fn unit(&self, worker: usize, command: Command) {
        assert!(matches!(self.send(worker, command).outcome, Outcome::Unit));
    }
    fn token(&self, worker: usize, token: Token, instruction: Instruction) -> Token {
        match self.send(worker, Command::Run(token, instruction)).outcome {
            Outcome::Continue(token) => token,
            other => panic!("expected runnable token, got {other:?}"),
        }
    }
    fn pop_guest(&self, worker: usize, task: usize) -> Token {
        match self.send(worker, Command::GuestPop(task)).outcome {
            Outcome::Child(Some(token)) => token,
            other => panic!("expected actual child, got {other:?}"),
        }
    }
    fn park(&self, worker: usize, token: Token) -> (Token, Request) {
        match self
            .send(worker, Command::Run(token, Instruction::Request(1)))
            .outcome
        {
            Outcome::Parked(token, request) => (token, request),
            other => panic!("expected parked token, got {other:?}"),
        }
    }
    fn reply(&self, worker: usize, request: Request, text: &str) -> Request {
        match self
            .send(worker, Command::Reply(request, text.into()))
            .outcome
        {
            Outcome::Ack(ack) => ack,
            other => panic!("expected acknowledgment, got {other:?}"),
        }
    }
    fn resume(&self, worker: usize, token: Token, ack: Request) -> (Token, ThreadId) {
        let report = self.send(worker, Command::Resume(token, ack));
        match report.outcome {
            Outcome::Continue(token) => (token, report.thread),
            other => panic!("expected legitimate resume, got {other:?}"),
        }
    }
    fn reject(&self, worker: usize, token: Token, ack: Request, expected: &str) -> Token {
        let before = self.heap.lock().unwrap().fingerprint();
        let report = self.send(worker, Command::Resume(token, ack));
        let token = match report.outcome {
            Outcome::Rejected(token, reason) => {
                assert_eq!(reason, expected);
                token
            }
            other => panic!("expected rejection, got {other:?}"),
        };
        assert_eq!(before, self.heap.lock().unwrap().fingerprint());
        token
    }
    fn finish(&self, worker: usize, token: Token) {
        let token = self.token(worker, token, Instruction::Start);
        let token = self.token(worker, token, Instruction::Observe);
        let token = self.token(worker, token, Instruction::Clear);
        self.unit(worker, Command::Run(token, Instruction::Finish));
    }
    fn view(&self, worker: usize) -> ViewObservation {
        match self.send(worker, Command::ObserveView).outcome {
            Outcome::Observed(view) => view,
            other => panic!("expected worker-resolved view, got {other:?}"),
        }
    }
}
impl Drop for Pool {
    fn drop(&mut self) {
        for sender in &self.senders {
            let _ = sender.send(Command::Stop);
        }
        for worker in self.workers.drain(..) {
            let _ = worker.join();
        }
    }
}

#[derive(Debug)]
struct Evidence {
    entry: ThreadId,
    resumed: ThreadId,
    heap_identity: usize,
    peak_guards: usize,
    final_frontier: u64,
    resumed_view: ViewObservation,
}

fn overlap() -> Evidence {
    let pool = Pool::new();
    let heap_identity = Arc::as_ptr(&pool.heap) as usize;
    pool.unit(0, Command::Localize(0, 0, "local-A".into()));
    pool.unit(1, Command::Select(1));
    pool.unit(1, Command::Localize(1, 0, "local-B".into()));
    pool.unit(0, Command::Select(0));
    let a = pool.pop_guest(0, 0);
    let start = pool.send(0, Command::Run(a, Instruction::Start));
    let entry = start.thread;
    let Outcome::Continue(a) = start.outcome else {
        panic!("owner start")
    };
    let a = pool.token(0, a, Instruction::Observe);
    let initial_view = pool.view(0);
    assert_eq!(
        (
            initial_view.task,
            initial_view.local.as_ref(),
            initial_view.shared.as_ref()
        ),
        (0, "local-A", "shared-before")
    );
    let (a, first) = pool.park(0, a);
    pool.unit(0, Command::Probe);
    let b = match pool.send(1, Command::PeerPop(first)).outcome {
        Outcome::Child(Some(b)) => b,
        other => panic!("expected B child, got {other:?}"),
    };
    {
        let vm = pool.heap.lock().unwrap();
        assert_eq!(vm.rows.iter().filter(|r| r.active.is_some()).count(), 2);
        assert_eq!(vm.tasks[0].control.as_ref().unwrap().ticket, 0);
        assert_eq!(vm.tasks[0].control.as_ref().unwrap().pc, 1);
        assert_eq!(
            vm.tasks[1].control.as_ref().unwrap().return_to,
            ReturnSite::Peer(first)
        );
        assert_eq!(vm.next_ticket, 2);
    }
    let b = pool.token(1, b, Instruction::Start);
    let b = pool.token(1, b, Instruction::Observe);
    let child_view = pool.view(1);
    assert_eq!(
        (
            child_view.task,
            child_view.local.as_ref(),
            child_view.shared.as_ref()
        ),
        (1, "local-B", "shared-before")
    );
    assert_eq!(
        (child_view.ticket, child_view.pc, child_view.frontier),
        (1, 1, 2)
    );
    let b = pool.token(1, b, Instruction::Clear);
    pool.unit(1, Command::Run(b, Instruction::Finish));
    {
        let vm = pool.heap.lock().unwrap();
        assert_eq!(
            vm.tasks[0].control.as_ref().unwrap().phase,
            Phase::Waiting(first)
        );
        assert_eq!(vm.tasks[1].work, Some(Work(first, Stage::AfterPop)));
        assert!(vm.cells[vm.tasks[1].observer.unwrap()].is_none());
        assert!(!vm.weak_alive(HANDLES[1]));
        assert!(vm.weak_alive(HANDLES[0]));
        assert_eq!(vm.holders[vm.shared_child], 1);
    }
    let first_ack = pool.reply(1, first, "shared-first");
    let (a, resumed) = pool.resume(1, a, first_ack);
    assert_ne!(entry, resumed);
    let resumed_view = pool.view(1);
    assert_eq!(
        (
            resumed_view.task,
            resumed_view.local.as_ref(),
            resumed_view.shared.as_ref()
        ),
        (0, "local-A", "shared-first")
    );
    assert_eq!(
        (resumed_view.ticket, resumed_view.pc, resumed_view.frontier),
        (0, 1, 2)
    );
    {
        let vm = pool.heap.lock().unwrap();
        assert_eq!(vm.next_ticket, 2);
        assert_eq!(vm.text(vm.shared).as_ref(), "shared-first");
        assert_eq!(vm.tasks[0].control.as_ref().unwrap().ticket, 0);
    }
    let (a, second) = pool.park(1, a);
    assert_eq!((first.ticket, first.pc), (second.ticket, second.pc));
    assert_ne!(first.id, second.id);
    pool.unit(1, Command::Probe);
    let before_weak = {
        let vm = pool.heap.lock().unwrap();
        assert!(vm.scalar_weak_alive(*vm.tasks[1].view.last().unwrap()));
        assert!(!vm.weak_alive(Handle(HANDLES[0].0, HANDLES[0].1 + 1)));
        vm.rows[0].owners
    };
    assert!(matches!(
        pool.send(0, Command::PeerPop(second)).outcome,
        Outcome::Child(None)
    ));
    assert_eq!(pool.heap.lock().unwrap().rows[0].owners, before_weak);
    let second_ack = pool.reply(0, second, "shared-second");
    let a = pool.reject(0, a, first_ack, "obsolete-ack");
    let (a, _) = pool.resume(0, a, second_ack);
    let current_view = pool.view(0);
    assert_eq!(
        (current_view.local.as_ref(), current_view.shared.as_ref()),
        ("local-A", "shared-second")
    );
    let a = pool.token(1, a, Instruction::Clear);
    pool.unit(1, Command::Run(a, Instruction::Finish));
    pool.unit(0, Command::Restore(0));
    pool.unit(1, Command::Select(1));
    pool.unit(1, Command::Restore(1));
    let vm = pool.heap.lock().unwrap();
    assert_eq!(Arc::as_ptr(&pool.heap) as usize, heap_identity);
    assert_eq!(vm.text(vm.tasks[0].view[0]).as_ref(), "base-A");
    assert_eq!(vm.text(vm.tasks[1].view[0]).as_ref(), "base-B");
    assert_eq!(vm.text(vm.shared).as_ref(), "shared-second");
    assert_eq!(vm.tasks[0].view[1], vm.tasks[1].view[1]);
    assert!(
        vm.rows
            .iter()
            .all(|r| r.owners == 0 && !r.live && r.active.is_none() && r.canonical.is_none())
    );
    assert!(vm.cells[vm.shared_child].is_none());
    assert_eq!(vm.dispatched, [0, 1]);
    assert_eq!(vm.returned, [(1, 1, 1), (0, 0, 0)]);
    assert_eq!(
        vm.events
            .iter()
            .filter(|e| matches!(e, Event::Dispatch(_, _)))
            .count(),
        2
    );
    assert!(vm.events.contains(&Event::Resume(first.id, 2)));
    Evidence {
        entry,
        resumed,
        heap_identity,
        peak_guards: vm.peak_guards,
        final_frontier: vm.next_ticket,
        resumed_view,
    }
}

fn busy_peer() {
    let pool = Pool::new();
    pool.unit(1, Command::Select(1));
    pool.unit(1, Command::Localize(1, 3, "temporary-last".into()));
    pool.unit(0, Command::Select(0));
    let a = pool.pop_guest(0, 0);
    let a = pool.token(0, a, Instruction::Start);
    let a = pool.token(0, a, Instruction::Observe);
    let (a, request) = pool.park(0, a);
    assert!(matches!(
        pool.send(1, Command::PeerPop(request)).outcome,
        Outcome::Child(None)
    ));
    let matching_ack = pool.reply(1, request, "busy-shared-write");
    pool.unit(1, Command::Restore(1));
    let b = pool.pop_guest(1, 1);
    let a = pool.reject(0, a, matching_ack, "busy-peer");
    pool.finish(1, b);
    let (a, _) = pool.resume(0, a, matching_ack);
    let a = pool.token(0, a, Instruction::Clear);
    pool.unit(0, Command::Run(a, Instruction::Finish));
    let vm = pool.heap.lock().unwrap();
    assert_eq!(vm.next_ticket, 2);
    assert_eq!(vm.text(vm.shared).as_ref(), "busy-shared-write");
    assert_eq!(vm.returned, [(1, 1, 1), (0, 0, 0)]);
}

fn main() {
    let evidence = overlap();
    busy_peer();
    println!(
        "owner entry={:?} resumed={:?}; one heap={:#x}; peak guards={} frontier={}",
        evidence.entry,
        evidence.resumed,
        evidence.heap_identity,
        evidence.peak_guards,
        evidence.final_frontier
    );
    println!(
        "B returned through exact A request; current shared write and locals retained; obsolete and matching-busy acknowledgments rejected"
    );
    println!(
        "resumed worker resolved task={} local={:?} shared={:?} ticket={} pc={} frontier={}",
        evidence.resumed_view.task,
        evidence.resumed_view.local,
        evidence.resumed_view.shared,
        evidence.resumed_view.ticket,
        evidence.resumed_view.pc,
        evidence.resumed_view.frontier
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn two_targets_overlap_and_owner_migrates_on_one_current_heap() {
        let evidence = overlap();
        assert_eq!(evidence.peak_guards, 2);
    }
    #[test]
    fn rejects_obsolete_ack_after_later_reply_at_same_pc() {
        overlap();
    }
    #[test]
    fn rejects_matching_ack_while_peer_owns_a_new_finalizer() {
        busy_peer();
    }
    #[test]
    fn strings_share_cow_backing_without_conflating_scalar_identity() {
        let mut vm = Vm::new();
        let [a, b] = vm.cow_cells;
        assert_ne!(a, b);
        assert!(Arc::ptr_eq(vm.text(a), vm.text(b)));
        let original_bytes = vm.text(b).as_bytes().to_vec();
        let Some(Value::Text(backing)) = &mut vm.cells[a] else {
            unreachable!()
        };
        Arc::make_mut(backing).make_ascii_uppercase();
        assert_eq!(vm.text(b).as_bytes(), original_bytes);
        assert_eq!(vm.text(a).as_bytes(), original_bytes.to_ascii_uppercase());
        assert!(!Arc::ptr_eq(vm.text(a), vm.text(b)));
        let unique_pointer = Arc::as_ptr(vm.text(a));
        let Some(Value::Text(backing)) = &mut vm.cells[a] else {
            unreachable!()
        };
        Arc::make_mut(backing).make_ascii_lowercase();
        assert!(std::ptr::eq(unique_pointer, Arc::as_ptr(vm.text(a))));
        assert_eq!(vm.text(a).as_bytes(), original_bytes);
        vm.validate();
    }
    #[test]
    fn guest_pop_cannot_steal_selection_before_mutating_the_view() {
        let mut vm = Vm::new();
        let _a = vm.guest_pop(0).unwrap();
        let before = vm.fingerprint();
        let peer_view = vm.tasks[1].view.clone();
        let rejected = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| vm.guest_pop(1)));
        assert!(rejected.is_err());
        assert_eq!(before, vm.fingerprint());
        assert_eq!(peer_view, vm.tasks[1].view);
        vm.validate();
    }
}
