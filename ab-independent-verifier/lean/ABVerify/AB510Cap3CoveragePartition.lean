/-
Shared compositional lemmas for assembling CAP3 symmetry-coverage chunks.
These replace global computation of a 30,240-element list equality with
small proofs about `List.zip`, `List.take`, and `List.drop`.
-/
import ABVerify.Enumeration

namespace ABVerify

theorem ab510Cap3MapFstZipEqTake {α β : Type} (xs : List α) (ys : List β) :
    (xs.zip ys).map Prod.fst = xs.take ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [ih]

theorem ab510Cap3ZipSliceCodesEq {α β : Type} (xs : List α) (ys : List β)
    (start size : Nat) (hlen : ys.length = size) :
    (((xs.drop start).take size).zip ys).map Prod.fst = (xs.drop start).take size := by
  rw [ab510Cap3MapFstZipEqTake, hlen]
  simp only [List.take_take, Nat.min_self]

def ab510Cap3SlicesBySizes {α : Type} (xs : List α) : List Nat → List α
  | [] => []
  | size :: sizes => xs.take size ++ ab510Cap3SlicesBySizes (xs.drop size) sizes

theorem ab510Cap3SlicesBySizesAppend {α : Type} (xs : List α) (sizes₁ sizes₂ : List Nat) :
    ab510Cap3SlicesBySizes xs (sizes₁ ++ sizes₂) =
      ab510Cap3SlicesBySizes xs sizes₁ ++
        ab510Cap3SlicesBySizes (xs.drop sizes₁.sum) sizes₂ := by
  induction sizes₁ generalizing xs with
  | nil => simp [ab510Cap3SlicesBySizes]
  | cons size sizes ih =>
    simp [ab510Cap3SlicesBySizes, ih, List.drop_drop, List.append_assoc]

theorem ab510Cap3SlicesBySizesAppendDrop {α : Type} (xs : List α) (sizes : List Nat) :
    ab510Cap3SlicesBySizes xs sizes ++ xs.drop sizes.sum = xs := by
  induction sizes generalizing xs with
  | nil => simp [ab510Cap3SlicesBySizes]
  | cons size sizes ih =>
    calc
      ab510Cap3SlicesBySizes xs (size :: sizes) ++ xs.drop (size :: sizes).sum
          = xs.take size ++
              (ab510Cap3SlicesBySizes (xs.drop size) sizes ++ (xs.drop size).drop sizes.sum) := by
                simp [ab510Cap3SlicesBySizes, List.drop_drop, List.append_assoc]
      _ = xs.take size ++ xs.drop size := by rw [ih]
      _ = xs := List.take_append_drop size xs

end ABVerify
