import WheelWindows

namespace SixColumnWheels
open Strip Strip.Wheels
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def fm : Array Nat := #[18446744073709551615,0,0,1229782938247303441,0,0,9331882296111890817,578721382704613384,0,0,0,0,13836113602551201795,0,18014673391583296,0,0,0,0,0,0,0,0,0,17293822637553745935,0,0,1152921504875282432,52776558145536,0,576460752437641216,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18374686479671623680,0,0,1224979098644774912,0,0,9295429639482638336,576460752303423488,251658240,0,0,16777216,54043195528445952,0,0,0]
private def bm : Array Nat := #[281474993492033,281474993492033,281474993491969,281474993491969,281474993487873,281474993487873,36310272012451969,2533274941390857,281474976710657,281474976710657,281474976710657,281474976710657,281474976727041,281474976727041,18295873486192705,20547673299877961,65,65,1,1,1,1,129,9,268435457,268435457,268435457,268468225,4097,4097,4161,4169,4161,134221889,4097,4097,1,1,129,9,1,1,1,1,16385,16385,65,73,72057594037928001,72057594037928001,72057594037927937,72057594037927937,72057594037927937,72057594037927937,72057595111669889,648518347415093257,16777217,16777217,16777217,16809985,16781313,16781313,16781377,150999113]
private def fwd (a b : Row 6) := (fm[a.val]!).testBit b.val
private def bwd (a b : Row 6) := (bm[a.val]!).testBit b.val
private def pairs : List (Row 6 × Row 6) := [(0,0),(0,6),(0,12),(0,24),(0,48),(3,0),(3,12),(3,24),(3,48),(6,0),(6,7),(6,24),(6,48),(6,55),(7,3),(7,27),(7,51),(12,0),(12,14),(12,48),(14,6),(14,54),(24,0),(24,28),(27,28),(28,12),(48,56),(51,56),(54,56),(55,59),(56,24),(59,24)]
private def Closed (a b c : Row 6) : Prop :=
  (fwd a b = true → bwd a b = true → (a,b) ∈ pairs) ∧
  (fwd a b = true → legal a b c = true → fwd b c = true) ∧
  (bwd b c = true → legal a b c = true → bwd a b = true)
private instance (a b c : Row 6) : Decidable (Closed a b c) := by unfold Closed; infer_instance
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
private theorem row32 : ∀ b c, Closed 32 b c := by decide +kernel
private theorem row33 : ∀ b c, Closed 33 b c := by decide +kernel
private theorem row34 : ∀ b c, Closed 34 b c := by decide +kernel
private theorem row35 : ∀ b c, Closed 35 b c := by decide +kernel
private theorem row36 : ∀ b c, Closed 36 b c := by decide +kernel
private theorem row37 : ∀ b c, Closed 37 b c := by decide +kernel
private theorem row38 : ∀ b c, Closed 38 b c := by decide +kernel
private theorem row39 : ∀ b c, Closed 39 b c := by decide +kernel
private theorem row40 : ∀ b c, Closed 40 b c := by decide +kernel
private theorem row41 : ∀ b c, Closed 41 b c := by decide +kernel
private theorem row42 : ∀ b c, Closed 42 b c := by decide +kernel
private theorem row43 : ∀ b c, Closed 43 b c := by decide +kernel
private theorem row44 : ∀ b c, Closed 44 b c := by decide +kernel
private theorem row45 : ∀ b c, Closed 45 b c := by decide +kernel
private theorem row46 : ∀ b c, Closed 46 b c := by decide +kernel
private theorem row47 : ∀ b c, Closed 47 b c := by decide +kernel
private theorem row48 : ∀ b c, Closed 48 b c := by decide +kernel
private theorem row49 : ∀ b c, Closed 49 b c := by decide +kernel
private theorem row50 : ∀ b c, Closed 50 b c := by decide +kernel
private theorem row51 : ∀ b c, Closed 51 b c := by decide +kernel
private theorem row52 : ∀ b c, Closed 52 b c := by decide +kernel
private theorem row53 : ∀ b c, Closed 53 b c := by decide +kernel
private theorem row54 : ∀ b c, Closed 54 b c := by decide +kernel
private theorem row55 : ∀ b c, Closed 55 b c := by decide +kernel
private theorem row56 : ∀ b c, Closed 56 b c := by decide +kernel
private theorem row57 : ∀ b c, Closed 57 b c := by decide +kernel
private theorem row58 : ∀ b c, Closed 58 b c := by decide +kernel
private theorem row59 : ∀ b c, Closed 59 b c := by decide +kernel
private theorem row60 : ∀ b c, Closed 60 b c := by decide +kernel
private theorem row61 : ∀ b c, Closed 61 b c := by decide +kernel
private theorem row62 : ∀ b c, Closed 62 b c := by decide +kernel
private theorem row63 : ∀ b c, Closed 63 b c := by decide +kernel
private theorem valid (a b c : Row 6) : Closed a b c :=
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
  | ⟨32,_⟩ => row32 b c
  | ⟨33,_⟩ => row33 b c
  | ⟨34,_⟩ => row34 b c
  | ⟨35,_⟩ => row35 b c
  | ⟨36,_⟩ => row36 b c
  | ⟨37,_⟩ => row37 b c
  | ⟨38,_⟩ => row38 b c
  | ⟨39,_⟩ => row39 b c
  | ⟨40,_⟩ => row40 b c
  | ⟨41,_⟩ => row41 b c
  | ⟨42,_⟩ => row42 b c
  | ⟨43,_⟩ => row43 b c
  | ⟨44,_⟩ => row44 b c
  | ⟨45,_⟩ => row45 b c
  | ⟨46,_⟩ => row46 b c
  | ⟨47,_⟩ => row47 b c
  | ⟨48,_⟩ => row48 b c
  | ⟨49,_⟩ => row49 b c
  | ⟨50,_⟩ => row50 b c
  | ⟨51,_⟩ => row51 b c
  | ⟨52,_⟩ => row52 b c
  | ⟨53,_⟩ => row53 b c
  | ⟨54,_⟩ => row54 b c
  | ⟨55,_⟩ => row55 b c
  | ⟨56,_⟩ => row56 b c
  | ⟨57,_⟩ => row57 b c
  | ⟨58,_⟩ => row58 b c
  | ⟨59,_⟩ => row59 b c
  | ⟨60,_⟩ => row60 b c
  | ⟨61,_⟩ => row61 b c
  | ⟨62,_⟩ => row62 b c
  | ⟨63,_⟩ => row63 b c
  | ⟨k+64,h⟩ => by omega

private def proofCore : Core 6 where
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
theorem wheel_decomposition (xs : List (Row 6))
    (h : legalFrom (blank 6) (blank 6) xs = true) :
    allWindows (blank 6 :: blank 6 :: (xs ++ [blank 6,blank 6])) :=
  allLegalBoards proofCore xs h

#print axioms wheel_decomposition
end SixColumnWheels
