import FiveColumnWheels
import SixColumnWheels


namespace OneColumnWheels
open Strip Strip.Wheels
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def fm : Array Nat := #[3,0]
private def bm : Array Nat := #[1,1]
private def fwd (a b : Row 1) := (fm[a.val]!).testBit b.val
private def bwd (a b : Row 1) := (bm[a.val]!).testBit b.val
private def pairs : List (Row 1 × Row 1) := [(0,0)]
private def Closed (a b c : Row 1) : Prop :=
  (fwd a b = true → bwd a b = true → (a,b) ∈ pairs) ∧
  (fwd a b = true → legal a b c = true → fwd b c = true) ∧
  (bwd b c = true → legal a b c = true → bwd a b = true)
private instance (a b c : Row 1) : Decidable (Closed a b c) := by unfold Closed; infer_instance
private theorem row0 : ∀ b c, Closed 0 b c := by decide +kernel
private theorem row1 : ∀ b c, Closed 1 b c := by decide +kernel
private theorem valid (a b c : Row 1) : Closed a b c :=
  match a with
  | ⟨0,_⟩ => row0 b c
  | ⟨1,_⟩ => row1 b c
  | ⟨k+2,h⟩ => by omega

private def proofCore : Core 1 where
  fwd := fwd
  bwd := bwd
  pairs := pairs
  start := by decide
  stop := by decide
  central a b := (valid a b 0).1
  forward a b c := (valid a b c).2.1
  backward a b c := (valid a b c).2.2
  checked := by decide +kernel

/-- Every black cell has exactly one fully occupied seven-cell wheel around it,
and every black neighbour belongs to the same wheel. -/
theorem wheel_decomposition (xs : List (Row 1))
    (h : legalFrom (blank 1) (blank 1) xs = true) :
    allWindows (blank 1 :: blank 1 :: (xs ++ [blank 1,blank 1])) :=
  allLegalBoards proofCore xs h

#print axioms wheel_decomposition
end OneColumnWheels


namespace TwoColumnWheels
open Strip Strip.Wheels
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def fm : Array Nat := #[15,0,0,0]
private def bm : Array Nat := #[1,1,1,1]
private def fwd (a b : Row 2) := (fm[a.val]!).testBit b.val
private def bwd (a b : Row 2) := (bm[a.val]!).testBit b.val
private def pairs : List (Row 2 × Row 2) := [(0,0)]
private def Closed (a b c : Row 2) : Prop :=
  (fwd a b = true → bwd a b = true → (a,b) ∈ pairs) ∧
  (fwd a b = true → legal a b c = true → fwd b c = true) ∧
  (bwd b c = true → legal a b c = true → bwd a b = true)
private instance (a b c : Row 2) : Decidable (Closed a b c) := by unfold Closed; infer_instance
private theorem row0 : ∀ b c, Closed 0 b c := by decide +kernel
private theorem row1 : ∀ b c, Closed 1 b c := by decide +kernel
private theorem row2 : ∀ b c, Closed 2 b c := by decide +kernel
private theorem row3 : ∀ b c, Closed 3 b c := by decide +kernel
private theorem valid (a b c : Row 2) : Closed a b c :=
  match a with
  | ⟨0,_⟩ => row0 b c
  | ⟨1,_⟩ => row1 b c
  | ⟨2,_⟩ => row2 b c
  | ⟨3,_⟩ => row3 b c
  | ⟨k+4,h⟩ => by omega

private def proofCore : Core 2 where
  fwd := fwd
  bwd := bwd
  pairs := pairs
  start := by decide
  stop := by decide
  central a b := (valid a b 0).1
  forward a b c := (valid a b c).2.1
  backward a b c := (valid a b c).2.2
  checked := by decide +kernel

/-- Every black cell has exactly one fully occupied seven-cell wheel around it,
and every black neighbour belongs to the same wheel. -/
theorem wheel_decomposition (xs : List (Row 2))
    (h : legalFrom (blank 2) (blank 2) xs = true) :
    allWindows (blank 2 :: blank 2 :: (xs ++ [blank 2,blank 2])) :=
  allLegalBoards proofCore xs h

#print axioms wheel_decomposition
end TwoColumnWheels


namespace ThreeColumnWheels
open Strip Strip.Wheels
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def fm : Array Nat := #[255,0,0,17,0,0,128,8]
private def bm : Array Nat := #[65,65,1,1,1,1,129,9]
private def fwd (a b : Row 3) := (fm[a.val]!).testBit b.val
private def bwd (a b : Row 3) := (bm[a.val]!).testBit b.val
private def pairs : List (Row 3 × Row 3) := [(0,0),(0,6),(3,0),(6,7),(7,3)]
private def Closed (a b c : Row 3) : Prop :=
  (fwd a b = true → bwd a b = true → (a,b) ∈ pairs) ∧
  (fwd a b = true → legal a b c = true → fwd b c = true) ∧
  (bwd b c = true → legal a b c = true → bwd a b = true)
private instance (a b c : Row 3) : Decidable (Closed a b c) := by unfold Closed; infer_instance
private theorem row0 : ∀ b c, Closed 0 b c := by decide +kernel
private theorem row1 : ∀ b c, Closed 1 b c := by decide +kernel
private theorem row2 : ∀ b c, Closed 2 b c := by decide +kernel
private theorem row3 : ∀ b c, Closed 3 b c := by decide +kernel
private theorem row4 : ∀ b c, Closed 4 b c := by decide +kernel
private theorem row5 : ∀ b c, Closed 5 b c := by decide +kernel
private theorem row6 : ∀ b c, Closed 6 b c := by decide +kernel
private theorem row7 : ∀ b c, Closed 7 b c := by decide +kernel
private theorem valid (a b c : Row 3) : Closed a b c :=
  match a with
  | ⟨0,_⟩ => row0 b c
  | ⟨1,_⟩ => row1 b c
  | ⟨2,_⟩ => row2 b c
  | ⟨3,_⟩ => row3 b c
  | ⟨4,_⟩ => row4 b c
  | ⟨5,_⟩ => row5 b c
  | ⟨6,_⟩ => row6 b c
  | ⟨7,_⟩ => row7 b c
  | ⟨k+8,h⟩ => by omega

private def proofCore : Core 3 where
  fwd := fwd
  bwd := bwd
  pairs := pairs
  start := by decide
  stop := by decide
  central a b := (valid a b 0).1
  forward a b c := (valid a b c).2.1
  backward a b c := (valid a b c).2.2
  checked := by decide +kernel

/-- Every black cell has exactly one fully occupied seven-cell wheel around it,
and every black neighbour belongs to the same wheel. -/
theorem wheel_decomposition (xs : List (Row 3))
    (h : legalFrom (blank 3) (blank 3) xs = true) :
    allWindows (blank 3 :: blank 3 :: (xs ++ [blank 3,blank 3])) :=
  allLegalBoards proofCore xs h

#print axioms wheel_decomposition
end ThreeColumnWheels


namespace FourColumnWheels
open Strip Strip.Wheels
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def fm : Array Nat := #[65535,0,0,4369,0,0,33153,2056,0,0,0,0,49152,0,64,0]
private def bm : Array Nat := #[4161,4161,4097,4097,1,1,129,9,1,1,1,1,16385,16385,65,73]
private def fwd (a b : Row 4) := (fm[a.val]!).testBit b.val
private def bwd (a b : Row 4) := (bm[a.val]!).testBit b.val
private def pairs : List (Row 4 × Row 4) := [(0,0),(0,6),(0,12),(3,0),(3,12),(6,0),(6,7),(7,3),(12,14),(14,6)]
private def Closed (a b c : Row 4) : Prop :=
  (fwd a b = true → bwd a b = true → (a,b) ∈ pairs) ∧
  (fwd a b = true → legal a b c = true → fwd b c = true) ∧
  (bwd b c = true → legal a b c = true → bwd a b = true)
private instance (a b c : Row 4) : Decidable (Closed a b c) := by unfold Closed; infer_instance
private theorem row0 : ∀ b c, Closed 0 b c := by decide +kernel
private theorem row1 : ∀ b c, Closed 1 b c := by decide +kernel
private theorem row2 : ∀ b c, Closed 2 b c := by decide +kernel
private theorem row3 : ∀ b c, Closed 3 b c := by decide +kernel
private theorem row4 : ∀ b c, Closed 4 b c := by decide +kernel
private theorem row5 : ∀ b c, Closed 5 b c := by decide +kernel
private theorem row6 : ∀ b c, Closed 6 b c := by decide +kernel
private theorem row7 : ∀ b c, Closed 7 b c := by decide +kernel
private theorem row8 : ∀ b c, Closed 8 b c := by decide +kernel
private theorem row9 : ∀ b c, Closed 9 b c := by decide +kernel
private theorem row10 : ∀ b c, Closed 10 b c := by decide +kernel
private theorem row11 : ∀ b c, Closed 11 b c := by decide +kernel
private theorem row12 : ∀ b c, Closed 12 b c := by decide +kernel
private theorem row13 : ∀ b c, Closed 13 b c := by decide +kernel
private theorem row14 : ∀ b c, Closed 14 b c := by decide +kernel
private theorem row15 : ∀ b c, Closed 15 b c := by decide +kernel
private theorem valid (a b c : Row 4) : Closed a b c :=
  match a with
  | ⟨0,_⟩ => row0 b c
  | ⟨1,_⟩ => row1 b c
  | ⟨2,_⟩ => row2 b c
  | ⟨3,_⟩ => row3 b c
  | ⟨4,_⟩ => row4 b c
  | ⟨5,_⟩ => row5 b c
  | ⟨6,_⟩ => row6 b c
  | ⟨7,_⟩ => row7 b c
  | ⟨8,_⟩ => row8 b c
  | ⟨9,_⟩ => row9 b c
  | ⟨10,_⟩ => row10 b c
  | ⟨11,_⟩ => row11 b c
  | ⟨12,_⟩ => row12 b c
  | ⟨13,_⟩ => row13 b c
  | ⟨14,_⟩ => row14 b c
  | ⟨15,_⟩ => row15 b c
  | ⟨k+16,h⟩ => by omega

private def proofCore : Core 4 where
  fwd := fwd
  bwd := bwd
  pairs := pairs
  start := by decide
  stop := by decide
  central a b := (valid a b 0).1
  forward a b c := (valid a b c).2.1
  backward a b c := (valid a b c).2.2
  checked := by decide +kernel

/-- Every black cell has exactly one fully occupied seven-cell wheel around it,
and every black neighbour belongs to the same wheel. -/
theorem wheel_decomposition (xs : List (Row 4))
    (h : legalFrom (blank 4) (blank 4) xs = true) :
    allWindows (blank 4 :: blank 4 :: (xs ++ [blank 4,blank 4])) :=
  allLegalBoards proofCore xs h

#print axioms wheel_decomposition
end FourColumnWheels

namespace Strip.Wheels
/-- Every black site of every board of positive width at most six belongs to exactly
one seven-site wheel; all its black neighbours belong to that same wheel. -/
theorem wheels_up_to_six (w : Nat) (hw : 1 ≤ w) (hmax : w ≤ 6) (xs : List (Row w))
    (h : legalFrom (blank w) (blank w) xs = true) :
    allWindows (blank w :: blank w :: (xs ++ [blank w,blank w])) := by
  match w with
  | 0 => omega
  | 1 => exact OneColumnWheels.wheel_decomposition xs h
  | 2 => exact TwoColumnWheels.wheel_decomposition xs h
  | 3 => exact ThreeColumnWheels.wheel_decomposition xs h
  | 4 => exact FourColumnWheels.wheel_decomposition xs h
  | 5 => exact FiveColumnWheels.wheel_decomposition xs h
  | 6 => exact SixColumnWheels.wheel_decomposition xs h
  | k+7 => omega

/-- A known seven-column witness, independently checked using the same site predicate. -/
theorem width_seven_failure : ∃ xs : List (Row 7), xs.length = 7 ∧
    legalFrom (blank 7) (blank 7) xs = true ∧
    ¬ allWindows (blank 7 :: blank 7 :: (xs ++ [blank 7,blank 7])) := by
  refine ⟨[120, 108, 66, 99, 33, 27, 15],rfl,by decide +kernel,?_⟩
  intro h
  have bad : window (blank 7) (blank 7) 120 108 66 = false := by decide +kernel
  exact Bool.noConfusion (h.1.symm.trans bad)

#print axioms wheels_up_to_six
#print axioms width_seven_failure
end Strip.Wheels
