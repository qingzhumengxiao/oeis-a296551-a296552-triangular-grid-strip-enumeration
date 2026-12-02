import WheelWindows

namespace FiveColumnWheels
open Strip Strip.Wheels
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def fm : Array Nat := #[4294967295,0,0,286331153,0,0,2172748161,134744072,0,0,0,0,3221471235,0,4194368,0,0,0,0,0,0,0,0,0,4026531840,0,0,268435456,12288,0,134217728,0]
private def bm : Array Nat := #[16781377,16781377,16781313,16781313,16777217,16777217,16777345,150994953,1,1,1,1,16385,16385,65,73,65,65,1,1,1,1,129,9,268435457,268435457,268435457,268468225,4097,4097,4161,4169]
private def fwd (a b : Row 5) := (fm[a.val]!).testBit b.val
private def bwd (a b : Row 5) := (bm[a.val]!).testBit b.val
private def pairs : List (Row 5 × Row 5) := [(0,0),(0,6),(0,12),(0,24),(3,0),(3,12),(3,24),(6,0),(6,7),(6,24),(7,3),(7,27),(12,0),(12,14),(14,6),(24,28),(27,28),(28,12)]
private def Closed (a b c : Row 5) : Prop :=
  (fwd a b = true → bwd a b = true → (a,b) ∈ pairs) ∧
  (fwd a b = true → legal a b c = true → fwd b c = true) ∧
  (bwd b c = true → legal a b c = true → bwd a b = true)
private instance (a b c : Row 5) : Decidable (Closed a b c) := by unfold Closed; infer_instance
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
private theorem row16 : ∀ b c, Closed 16 b c := by decide +kernel
private theorem row17 : ∀ b c, Closed 17 b c := by decide +kernel
private theorem row18 : ∀ b c, Closed 18 b c := by decide +kernel
private theorem row19 : ∀ b c, Closed 19 b c := by decide +kernel
private theorem row20 : ∀ b c, Closed 20 b c := by decide +kernel
private theorem row21 : ∀ b c, Closed 21 b c := by decide +kernel
private theorem row22 : ∀ b c, Closed 22 b c := by decide +kernel
private theorem row23 : ∀ b c, Closed 23 b c := by decide +kernel
private theorem row24 : ∀ b c, Closed 24 b c := by decide +kernel
private theorem row25 : ∀ b c, Closed 25 b c := by decide +kernel
private theorem row26 : ∀ b c, Closed 26 b c := by decide +kernel
private theorem row27 : ∀ b c, Closed 27 b c := by decide +kernel
private theorem row28 : ∀ b c, Closed 28 b c := by decide +kernel
private theorem row29 : ∀ b c, Closed 29 b c := by decide +kernel
private theorem row30 : ∀ b c, Closed 30 b c := by decide +kernel
private theorem row31 : ∀ b c, Closed 31 b c := by decide +kernel
private theorem valid (a b c : Row 5) : Closed a b c :=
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
  | ⟨16,_⟩ => row16 b c
  | ⟨17,_⟩ => row17 b c
  | ⟨18,_⟩ => row18 b c
  | ⟨19,_⟩ => row19 b c
  | ⟨20,_⟩ => row20 b c
  | ⟨21,_⟩ => row21 b c
  | ⟨22,_⟩ => row22 b c
  | ⟨23,_⟩ => row23 b c
  | ⟨24,_⟩ => row24 b c
  | ⟨25,_⟩ => row25 b c
  | ⟨26,_⟩ => row26 b c
  | ⟨27,_⟩ => row27 b c
  | ⟨28,_⟩ => row28 b c
  | ⟨29,_⟩ => row29 b c
  | ⟨30,_⟩ => row30 b c
  | ⟨31,_⟩ => row31 b c
  | ⟨k+32,h⟩ => by omega

private def proofCore : Core 5 where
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
theorem wheel_decomposition (xs : List (Row 5))
    (h : legalFrom (blank 5) (blank 5) xs = true) :
    allWindows (blank 5 :: blank 5 :: (xs ++ [blank 5,blank 5])) :=
  allLegalBoards proofCore xs h

#print axioms wheel_decomposition
end FiveColumnWheels
