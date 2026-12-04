import ABGame.Checker

namespace ABGame

structure TreeNode (p c : Nat) where
  guess : Code p c
  edges : List (Feedback × Nat)

def checkedCode (p c : Nat) (symbols : List Nat) : Option (Code p c) := do
  let xs ← symbols.mapM fun n => if h : n < c then some (⟨n, h⟩ : Symbol c) else none
  if h : xs.length = p ∧ xs.Nodup then some ⟨xs, h⟩ else none

private def parseLegacyCode (p c : Nat) (token : String) : Option (Code p c) := do
  let fields := if token.contains ',' then (token.splitOn ",") else
    token.toList.map (fun ch => String.singleton ch)
  let symbols ← fields.mapM fun field => do
    let n ← if field == "A" then some 10 else field.toNat?
    if n = 0 then none else some (n - 1)
  checkedCode p c symbols

private def parseReply (token : String) : Option Feedback := do
  match token.splitOn "A" with
  | [a, rest] =>
    match rest.splitOn "B" with
    | [b, ""] => return (← a.toNat?, ← b.toNat?)
    | _ => none
  | _ => none

private def parseEdge (token : String) : Option (Feedback × Nat) := do
  match token.splitOn ":" with
  | [reply, child] => return (← parseReply reply, ← child.toNat?)
  | _ => none

private def parseNode (p c : Nat) (tokens : List String) : Option (Nat × TreeNode p c) := do
  match tokens with
  | id :: depth :: guess :: size :: edges =>
    let node ← id.toNat?
    let _ ← depth.toNat?
    let code ← parseLegacyCode p c guess
    let declaredSize ← size.toNat?
    let edges ← edges.mapM parseEdge
    if edges.length = declaredSize then
      return (node, ⟨code, edges⟩)
    else none
  | _ => none

private def certificateLines (data : String) : List (List String) :=
  let lines := (data.splitOn "\n").map fun line =>
    ((((line.replace "\t" " ").trimAscii.toString).splitOn " ").filter (· != ""))
  lines.filter fun fields => !(fields.isEmpty || (fields.headD "").startsWith "#")

/-- Only replay determines whether parsed data proves the upper bound. -/
def parseTree (p c : Nat) (contents : String) : Option (Nat × Machine p c) := do
  let rows ← (certificateLines contents).mapM (parseNode p c)
  let (root, _) ← rows.head?
  let mut nodes : Array (Option (TreeNode p c)) := Array.replicate rows.length none
  for (id, node) in rows do
    if id >= nodes.size || (nodes[id]?.join).isSome then return ← none
    nodes := nodes.set! id (some node)
  let find := fun id => nodes[id]?.join
  return (root, {
    guess := fun n => (find n).map TreeNode.guess
    next := fun n reply => (find n).bind fun node =>
      (node.edges.find? (fun edge => edge.1 == reply)).map Prod.snd
  })

def fileUpperCheck (p c budget : Nat) (data : String) : Bool :=
  match parseTree p c data with
  | none => false
  | some (root, machine) => machine.check root budget

theorem fileUpperCheck_sound (fallback : Code p c) (data : String)
    (ok : fileUpperCheck p c budget data = true) : Upper p c budget := by
  unfold fileUpperCheck at ok
  split at ok
  · contradiction
  · rename_i root machine _
    exact machine.check_sound root budget fallback ok

private def parseRefutationRow (p c : Nat) (tokens : List String) :
    Option ((Nat × List Nat) × (Feedback × Nat)) := do
  match tokens with
  | [node, guess, reply, child] =>
    let g ← parseLegacyCode p c guess
    return ((← node.toNat?, g.val.map Fin.val), (← parseReply reply, ← child.toNat?))
  | _ => none

def parseExplicitRefutation (p c : Nat) (data : String) : Option (RefutationTable p c) := do
  let rows ← (certificateLines data).mapM (parseRefutationRow p c)
  return fun node guess =>
    (rows.find? (fun entry => entry.1 == (node, guess.val.map Fin.val))).map Prod.snd

def fileLowerCheck (p c depth : Nat) (data : String) : Bool :=
  match parseExplicitRefutation p c data with
  | none => false
  | some table => checkRefutation table (allCodes p c) 0 depth

theorem fileLowerCheck_sound (data : String) (ok : fileLowerCheck p c depth data = true) :
    Lower p c depth := by
  unfold fileLowerCheck at ok
  split at ok
  · contradiction
  · rename_i table _
    apply lower_of_refutation
    apply (refutable_congr (s := fun s => s ∈ allCodes p c) (fun s => by
      simp [mem_allCodes s])).mp
    exact checkRefutation_sound table (allCodes p c) 0 depth ok

end ABGame
