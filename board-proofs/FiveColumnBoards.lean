import BoardPaths

namespace FiveColumnBoards
open Strip
set_option maxRecDepth 30000
set_option maxHeartbeats 0
abbrev State := Fin 11

private def packed : Array Nat := #[
  22685491365747051773685216226053263632,
  22685491365747051773685216226053263632,
  22685491365747051773685216226036486416,
  22685491365747051773685216226036486416,
  22685491365747051773684653276083065104,
  22685491365747051773684653276083065104,
  22685491365747051773684653277156806928,
  22686464921408027053865002744144814352,
  22685491128062564230891640495451214096,
  22685491128062564230891640495451214096,
  22685491128062564230891640495451214096,
  22685491128062564230891640495451214096,
  22685491128062564231323986059678781712,
  22685491128062564231323986059678781712,
  22685491128062564230891640495568654608,
  22685491128062564230891640495568675088,
  22685491128062564230891640495467991312,
  22685491128062564230891640495467991312,
  22685491128062564230891640495451214096,
  22685491128062564230891640495451214096,
  22685491128062564230891640495451214096,
  22685491128062564230891640495451214096,
  22685491128062564230891640496524955920,
  22685491128062564230891640495451234576,
  22727029502930842851919884466084974864,
  22727029502930842851919884466084974864,
  22727029502930842851919884466084974864,
  22727029502930842862296178007546597648,
  22685491128062564230894173770241610000,
  22685491128062564230894173770241610000,
  22685491128062564230894173770359050512,
  22685491128062564230894173770359070992]
private def classify (a b : Row 5) : State :=
  ⟨((packed[a.val]! >>> (4*b.val)) % 16) % 11, Nat.mod_lt _ (by decide)⟩
private def terminal (s : State) : Nat :=
  if s.val ∈ [0, 6, 8, 10] then 1 else 0
private def next (s : State) : List State := match s.val with
  | 0 => [0, 2, 3, 4]
  | 2 => [5]
  | 3 => [7]
  | 4 => [9]
  | 5 => [6, 4]
  | 6 => [0, 3, 4]
  | 7 => [8]
  | 8 => [0, 4]
  | 9 => [10]
  | 10 => [0]
  | _ => []
private def certificate (a b : Row 5) : Prop :=
  ((if legal a b (blank 5) then 1 else 0) = terminal (classify a b)) ∧
  ((((rows 5).filter (legal a b)).map (classify b)).filter (· != (1 : State))) = next (classify a b)
private instance (a b : Row 5) : Decidable (certificate a b) := by
  unfold certificate
  infer_instance
private theorem checkRow0 : ∀ b, certificate 0 b := by decide +kernel
private theorem checkRow1 : ∀ b, certificate 1 b := by decide +kernel
private theorem checkRow2 : ∀ b, certificate 2 b := by decide +kernel
private theorem checkRow3 : ∀ b, certificate 3 b := by decide +kernel
private theorem checkRow4 : ∀ b, certificate 4 b := by decide +kernel
private theorem checkRow5 : ∀ b, certificate 5 b := by decide +kernel
private theorem checkRow6 : ∀ b, certificate 6 b := by decide +kernel
private theorem checkRow7 : ∀ b, certificate 7 b := by decide +kernel
private theorem checkRow8 : ∀ b, certificate 8 b := by decide +kernel
private theorem checkRow9 : ∀ b, certificate 9 b := by decide +kernel
private theorem checkRow10 : ∀ b, certificate 10 b := by decide +kernel
private theorem checkRow11 : ∀ b, certificate 11 b := by decide +kernel
private theorem checkRow12 : ∀ b, certificate 12 b := by decide +kernel
private theorem checkRow13 : ∀ b, certificate 13 b := by decide +kernel
private theorem checkRow14 : ∀ b, certificate 14 b := by decide +kernel
private theorem checkRow15 : ∀ b, certificate 15 b := by decide +kernel
private theorem checkRow16 : ∀ b, certificate 16 b := by decide +kernel
private theorem checkRow17 : ∀ b, certificate 17 b := by decide +kernel
private theorem checkRow18 : ∀ b, certificate 18 b := by decide +kernel
private theorem checkRow19 : ∀ b, certificate 19 b := by decide +kernel
private theorem checkRow20 : ∀ b, certificate 20 b := by decide +kernel
private theorem checkRow21 : ∀ b, certificate 21 b := by decide +kernel
private theorem checkRow22 : ∀ b, certificate 22 b := by decide +kernel
private theorem checkRow23 : ∀ b, certificate 23 b := by decide +kernel
private theorem checkRow24 : ∀ b, certificate 24 b := by decide +kernel
private theorem checkRow25 : ∀ b, certificate 25 b := by decide +kernel
private theorem checkRow26 : ∀ b, certificate 26 b := by decide +kernel
private theorem checkRow27 : ∀ b, certificate 27 b := by decide +kernel
private theorem checkRow28 : ∀ b, certificate 28 b := by decide +kernel
private theorem checkRow29 : ∀ b, certificate 29 b := by decide +kernel
private theorem checkRow30 : ∀ b, certificate 30 b := by decide +kernel
private theorem checkRow31 : ∀ b, certificate 31 b := by decide +kernel
private theorem valid (a b : Row 5) : certificate a b :=
  match a with
  | ⟨0, _⟩ => checkRow0 b
  | ⟨1, _⟩ => checkRow1 b
  | ⟨2, _⟩ => checkRow2 b
  | ⟨3, _⟩ => checkRow3 b
  | ⟨4, _⟩ => checkRow4 b
  | ⟨5, _⟩ => checkRow5 b
  | ⟨6, _⟩ => checkRow6 b
  | ⟨7, _⟩ => checkRow7 b
  | ⟨8, _⟩ => checkRow8 b
  | ⟨9, _⟩ => checkRow9 b
  | ⟨10, _⟩ => checkRow10 b
  | ⟨11, _⟩ => checkRow11 b
  | ⟨12, _⟩ => checkRow12 b
  | ⟨13, _⟩ => checkRow13 b
  | ⟨14, _⟩ => checkRow14 b
  | ⟨15, _⟩ => checkRow15 b
  | ⟨16, _⟩ => checkRow16 b
  | ⟨17, _⟩ => checkRow17 b
  | ⟨18, _⟩ => checkRow18 b
  | ⟨19, _⟩ => checkRow19 b
  | ⟨20, _⟩ => checkRow20 b
  | ⟨21, _⟩ => checkRow21 b
  | ⟨22, _⟩ => checkRow22 b
  | ⟨23, _⟩ => checkRow23 b
  | ⟨24, _⟩ => checkRow24 b
  | ⟨25, _⟩ => checkRow25 b
  | ⟨26, _⟩ => checkRow26 b
  | ⟨27, _⟩ => checkRow27 b
  | ⟨28, _⟩ => checkRow28 b
  | ⟨29, _⟩ => checkRow29 b
  | ⟨30, _⟩ => checkRow30 b
  | ⟨31, _⟩ => checkRow31 b
  | ⟨k+32, h⟩ => by omega

private def model : Boundary 5 State where
  classify := classify
  dead := 1
  terminal := terminal
  next := next
  dead_end := by decide
  dead_next := by decide
  valid := valid
private abbrev W := model.walk

private theorem start : ∀ s : State, W 10 s = W 9 s + 3 * W 6 s + W 4 s + 3 * W 3 s + W 0 s := by decide +kernel

private theorem allStates (n : Nat) (s : State) :
    W (n+10) s = W (n+9) s + 3 * W (n+6) s + W (n+4) s + 3 * W (n+3) s + W n s := by
  induction n generalizing s with
  | zero => simpa only [Nat.zero_add] using start s
  | succ n ih =>
    change sumAt (model.next s) (W (n+10)) = sumAt (model.next s) (W (n+9)) + 3 * sumAt (model.next s) (W (n+6)) + sumAt (model.next s) (W (n+4)) + 3 * sumAt (model.next s) (W (n+3)) + sumAt (model.next s) (W n)
    generalize model.next s = xs
    induction xs with
    | nil => simp [sumAt]
    | cons x xs hx =>
      simp only [sumAt,List.map_cons,List.sum_cons] at *
      have step := ih x
      omega

/-- Recurrence for every height, starting with the empty array. -/
theorem recurrence (n : Nat) : count 5 (n+10) = count 5 (n+9) + 3 * count 5 (n+6) + count 5 (n+4) + 3 * count 5 (n+3) + count 5 n := by
  simp only [model.count_eq]
  exact allStates n _

private theorem startClass : classify (blank 5) (blank 5) = 0 := by decide

/-- The empty board is included at height zero. -/
theorem initial : (List.range 10).map (count 5) = [1, 1, 1, 4, 7, 11, 18, 34, 59, 100] := by
  have h : count 5 = fun n => W n 0 := by
    funext n
    exact (model.count_eq n).trans (congrArg (W n) startClass)
  rw [h]
  decide +kernel

#print axioms recurrence
#print axioms initial
end FiveColumnBoards
