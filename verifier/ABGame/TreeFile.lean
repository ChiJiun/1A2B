import ABGame.Checker

namespace ABGame

structure TreeNode (p c : Nat) where
  guess : Code p c
  edges : List (Feedback × Nat)

def checkedCode (p c : Nat) (symbols : List Nat) : Option (Code p c) := do
  let xs ← symbols.mapM fun n => if h : n < c then some (⟨n, h⟩ : Symbol c) else none
  if h : xs.length = p ∧ xs.Nodup then some ⟨xs, h⟩ else none

def splitOnChar (sep : Char) (cs : List Char) : List (List Char) :=
  let rec go : List Char → List Char → List (List Char) → List (List Char)
    | [], cur, acc => (cur.reverse :: acc).reverse
    | ch :: rest, cur, acc =>
      if ch == sep then go rest [] (cur.reverse :: acc)
      else go rest (ch :: cur) acc
  go cs [] []

def splitWhitespace (cs : List Char) : List (List Char) :=
  let rec go : List Char → List Char → List (List Char) → List (List Char)
    | [], [], acc => acc.reverse
    | [], cur, acc => (cur.reverse :: acc).reverse
    | ch :: rest, cur, acc =>
      if ch == ' ' || ch == '\t' || ch == '\r' then
        if cur.isEmpty then go rest [] acc
        else go rest [] (cur.reverse :: acc)
      else go rest (ch :: cur) acc
  go cs [] []

def parseNatChars (cs : List Char) : Option Nat :=
  match cs with
  | [] => none
  | _ => cs.foldlM (fun acc ch =>
      if '0' ≤ ch && ch ≤ '9' then some (acc * 10 + (ch.toNat - '0'.toNat))
      else none) 0

def parseSymbolChar (ch : Char) : Option Nat :=
  if '1' ≤ ch && ch ≤ '9' then some (ch.toNat - '1'.toNat)
  else if 'A' ≤ ch && ch ≤ 'Z' then some (ch.toNat - 'A'.toNat + 9)
  else if 'a' ≤ ch && ch ≤ 'z' then some (ch.toNat - 'a'.toNat + 9)
  else none

def parseCodeChars (p c : Nat) (cs : List Char) : Option (Code p c) := do
  let symbols ←
    if cs.contains ',' then
      (splitOnChar ',' cs).mapM fun field => do
        let n ← parseNatChars field
        if n = 0 then none else some (n - 1)
    else
      cs.mapM parseSymbolChar
  checkedCode p c symbols

def parseReplyChars (cs : List Char) : Option Feedback := do
  match splitOnChar 'A' cs with
  | [a, rest] =>
    match splitOnChar 'B' rest with
    | [b, []] => return (← parseNatChars a, ← parseNatChars b)
    | _ => none
  | _ => none

private def parseEdgeChars (cs : List Char) : Option (Feedback × Nat) := do
  match splitOnChar ':' cs with
  | [reply, child] => return (← parseReplyChars reply, ← parseNatChars child)
  | _ => none

private def parseNodeChars (p c : Nat) (tokens : List (List Char)) : Option (Nat × TreeNode p c) := do
  match tokens with
  | id :: depth :: guess :: size :: edges =>
    let node ← parseNatChars id
    let _ ← parseNatChars depth
    let code ← parseCodeChars p c guess
    let declaredSize ← parseNatChars size
    let edges ← edges.mapM parseEdgeChars
    if edges.length = declaredSize then
      return (node, ⟨code, edges⟩)
    else none
  | _ => none

def certificateCharLines (data : String) : List (List (List Char)) :=
  let rawLines := splitOnChar '\n' data.toList
  let tokenized := rawLines.map splitWhitespace
  tokenized.filter fun fields =>
    match fields with
    | [] => false
    | ('#' :: _) :: _ => false
    | _ => true

/-- Only replay determines whether parsed data proves the upper bound. -/
def parseTree (p c : Nat) (contents : String) : Option (Nat × Machine p c) := do
  let rows ← (certificateCharLines contents).mapM (parseNodeChars p c)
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

private def parseRefutationRowChars (p c : Nat) (tokens : List (List Char)) :
    Option ((Nat × List Nat) × (Feedback × Nat)) := do
  match tokens with
  | [node, guess, reply, child] =>
    let g ← parseCodeChars p c guess
    return ((← parseNatChars node, g.val.map Fin.val), (← parseReplyChars reply, ← parseNatChars child))
  | _ => none

def parseExplicitRefutation (p c : Nat) (data : String) : Option (RefutationTable p c) := do
  let rows ← (certificateCharLines data).mapM (parseRefutationRowChars p c)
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
