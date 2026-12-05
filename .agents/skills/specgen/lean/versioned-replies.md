# Proving what a page shows after versioned replies

The TODO app saves a manual task order and reads it again when List refreshes or a new page opens.
A delayed reorder reply once replaced a newer List result and hid a task that the page already
showed. The fix compares account revisions when it receives a snapshot. The proof connects the
account write, the delivered reply, the selected revision, and the mounted render.
[TODO proof PR](https://github.com/inductivehq/examples/pull/54)

## Follow one write through the rendered result

1. **Record the write.** Start with the authenticated account and the exact reorder request. Record
   the revision and ordered rows at the atomic write. In TODO, `recordedReorderVersion` keeps this
   receipt. `recordsSuccessfulWrite` recovers it from the real reorder route result. A SELECT after
   the write can see another commit. Keep the write revision and the reply revision as separate
   fields in the proof. [Write receipt](https://github.com/inductivehq/examples/blob/1f38a333/todo/.inductive/lean/TodoSave/Server/AccountReorder/Defs.lean)
   [Route to mounted read](https://github.com/inductivehq/examples/blob/1f38a333/todo/.inductive/lean/TodoSave/Proof/AccountMountedOrder.lean)
2. **Identify the command and reply.** Derive the command from the lowered dispatch and keep the
   exact promise it starts. Use `Veact.Machine.MountedCommand.awaitPending` when one consumer owns
   the promise. Use `MountedCommand.awaitShared` when several consumers can read it. Supply a proof
   that the launch receipt and returned result describe the same command. In TODO, Add uses its
   optimistic ID and `CreateTaskSettled`. List uses `LoadCall.recorded` and `LoadCall.completionAt`
   to match the call number, response slot, and native Fetch promise. The promise for the whole
   List command settles after its application callback. Its result carries the callback observation.
   These await rules describe a fulfilled command promise. TODO records native request failures
   in the command result. Use an outcome rule if the caller handles rejection of the command itself.
   [Add](https://github.com/inductivehq/examples/blob/1f38a333/todo/.inductive/lean/TodoSave/Proof/AddFlow.lean)
   [List](https://github.com/inductivehq/examples/blob/1f38a333/todo/.inductive/lean/TodoSave/Proof/OrderingCollectionLoad.lean)
3. **Prove selection before adoption.** Check the lowered revision comparison, then prove its
   invariant across the permitted machine steps. TODO's `newerTodoSnapshot` keeps the greatest
   known revision, including any snapshot held while a create is pending. The callback applies
   that selected revision. An older or equal reply cannot replace the installed rows. With no
   newer snapshot pending, `ObservedSnapshotApplication.staleKeepsAppliedView` preserves the exact
   mounted page and its tree. If a newer snapshot was already pending, prove what its application
   renders. [Revision selection](https://github.com/inductivehq/examples/blob/1f38a333/todo/.inductive/lean/TodoMachine/AccountSnapshotSelection.lean)
   [Mounted application](https://github.com/inductivehq/examples/blob/1f38a333/todo/.inductive/lean/TodoSave/RefreshSnapshotApply.lean)
4. **Read the exact rendered result.** Tie the installed revision and page view to the callback
   that produced them. Use `MountedListRead` and `InstalledListShows` to get the order of the
   persisted IDs and the rows in the mounted tree. For a List that installs the same revision as
   the reorder write, `AccountHistory.sameRevision` supplies the same account rows. If a later
   revision is installed, use its own receipt. When the claim speaks about visible rows, prove the
   filter and Priority ties against that order and use `DomReads` to relate the tree to the page.
   [Mounted List evidence](https://github.com/inductivehq/examples/blob/1f38a333/todo/.inductive/lean/TodoSave/CollectionInstallation/Defs.lean)

To prove recovery, keep the write receipt when delivery of its reply fails. The old tab can close
without consuming a successful reply. Prove that the fresh page's own authenticated List installs
the persisted order it reads. `freshCollectionReadsAfterLostOrderCall` checks the commit, loss,
close, and versioned List sequence. `MountedReopenUsesWrite` connects a mounted read at that
revision to the saved IDs and rendered order. Model loss before the write as a separate schedule.
[Recovery proof](https://github.com/inductivehq/examples/blob/1f38a333/todo/.inductive/lean/TodoSave/Proof/TaskReorderRecovery.lean)

## Name the boundaries

| Boundary                    | What the proof uses                                                                                                                                                     |
| --------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Browser                     | The browser delivers the selected event, resolves or rejects the corresponding native promise, and installs the returned tree. A discarded page retires its callbacks.  |
| Authentication and database | The session supplies the authenticated account. The database executes the bound write atomically and provides the revision and rows for each observed account snapshot. |
| Application                 | The lowered code sends the selected command, compares revisions, selects and applies a snapshot, and renders it. The proof checks these rules and the displayed order.  |

## Replay the two schedules

The first run uses the same delivery steps as `stale_load_rows_ignored` and the versioned selection
steps from `versionedCollectionReadActions`. It delivers revision 7 after the page installs revision 8. The second run follows the existing `freshCollectionReadsAfterLostOrderCall` schedule. It commits
a reorder at revision 8, loses that call's reply, closes the first tab, and opens a new tab.
Both runs use the existing machine runner, which rejects a schedule with a disabled step.
[Earlier List replay](https://github.com/inductivehq/examples/blob/1f38a333/todo/.inductive/lean/TodoMachine/Scenarios.lean#L75)
[Commit and loss schedule](https://github.com/inductivehq/examples/blob/1f38a333/todo/.inductive/lean/TodoSave/Spec/FirstAccountRead.lean)

From `examples/todo/.inductive/lean`, run the following with `lake env lean` on a built checkout.
Both results are `true`. These replays check the machine schedules. The supporting proofs connect
those steps to the authenticated handler and mounted render.

```lean
import TodoMachine.Scenarios
import TodoSave.Spec.FirstAccountRead

open InductiveLean InductiveLean.StateMachine TodoMachine

private def tea : Row := { milk with key := utf16 "2", content := utf16 "Buy tea" }

private def showsNewOrder (state : machine.State) (tabIndex : Nat) : Bool :=
  match TodoSave.TabMachine.tabAt state 0 tabIndex with
  | none => false
  | some current =>
    current.rows.map Row.id == [tea.id, milk.id] &&
    current.collection.persisted == [tea.id, milk.id] &&
    current.accountSnapshots.adoptedRevision == 8

#eval
  let actions : List machine.Action :=
    [br 0 .prepareTab, tab 0 0 .load, .take 0, .server (.reorder [tea, milk]),
     tab 0 0 .load, .take 1, .deliver 1, tab 0 0 (.rememberLoad 1 8),
     tab 0 0 .prepareSnapshot, tab 0 0 (.adoptSnapshot []), .deliver 0,
     tab 0 0 (.rememberLoad 0 7)]
  (TodoMachine.system.run (start [milk, tea] 0 1) actions).any fun state =>
    showsNewOrder state 0

#eval
  let account := utf16 "demo"
  let database : List StoredTodo := [⟨account, 1, 0, some 2, milk⟩, ⟨account, 2, 0, some 4, tea⟩]
  let move : AccountMove := ⟨tea.id, milk.id, none, .before⟩
  let (updated, changed) := applyOrderWrite database account move
  let savedRows := (accountRows account updated).map StoredTodo.todo
  let actions := TodoSave.versionedCollectionReadActions 0 0 0 7 ++
    [br 0 (.sendReorder 0 move), .server (.reorder savedRows), .take 1, .fail 1, tab 0 0 .close] ++
    TodoSave.versionedCollectionReadActions 0 1 2 8
  changed && (TodoMachine.system.run (start [milk, tea] 0 1) actions).any fun state =>
    showsNewOrder state 1
```

For the browser replay with three overlapping creates, run this from `examples/todo`.

```sh
npm exec -- playwright install chromium
printf '%s\n' '{"submit":["A","B","C"],"complete":["A","B"]}' |
  npm --ignore-scripts run --silent replay:overlapping-creates
```

The replay prints `["B","A","C"]`. The account puts B before A, and C stays visible while pending.
