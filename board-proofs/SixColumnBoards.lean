import BoardPaths

namespace SixColumnBoards
open Strip
set_option maxRecDepth 30000
set_option maxHeartbeats 0
abbrev State := Fin 14

private def packed : Array Nat := #[
  7719472615821079720013139275459250245561156670777721087916054287447615410448,
  7719472615821079720013139275459250245561156670777721087916054287447615410448,
  7719472615821079720013139275459250245561156670777721087916054287447598633232,
  7719472615821079720013139275459250245561156670777721087916054287447598633232,
  7719472615821079720013139275459250245561156670777721087916053724497645211920,
  7719472615821079720013139275459250245561156670777721087916053724497645211920,
  7719472622561066386800799224126004017316064339187007193551196844774889951504,
  7719472615821182564047971850836884931135067478739943484187836172707166253328,
  7719472615821079720013139275459250245561156670540036600373260711717013360912,
  7719472615821079720013139275459250245561156670540036600373260711717013360912,
  7719472615821079720013139275459250245561156670540036600373260711717013360912,
  7719472615821079720013139275459250245561156670540036600373260711717013360912,
  7719472615821079720013139275459250245561156670540036600373765114875278856464,
  7719472615821079720013139275459250245561156670540036600373765114875278856464,
  7719472616242328886687368022250922356295838399815616981975457156734391488784,
  7719472616242431730722200597628557041869748234222178402967059255475850801424,
  7719472615821079694904732333912527190217998977709370935963838933860892086544,
  7719472615821079694904732333912527190217998977709370935963838933860892086544,
  7719472615821079694904732333912527190217998977709370935963838933860875309328,
  7719472615821079694904732333912527190217998977709370935963838933860875309328,
  7719472615821079694904732333912527190217998977709370935963838933860875309328,
  7719472615821079694904732333912527190217998977709370935963838933860875309328,
  7719472615821079694904732333912527190217998977709370935963838933862217486608,
  7719472615821079694904732333912527190217998977709370935963838933860875333904,
  7719472615821079694904732333912527190218045708381097749412495708327838290192,
  7719472615821079694904732333912527190218045708381097749412495708327838290192,
  7719472615821079694904732333912527190218045708381097749412495708327838290192,
  7719472615821079694904732333912527190218045708381097749424024923373906759952,
  7719472615821079694904732333912527190217998977709370935963841748610642415888,
  7719472615821079694904732333912527190217998977709370935963841748610642415888,
  7719472615821079694904732333912527190217998977709370935963841748610776633616,
  7719472615821079694904732333912527190217998977709370935963841748610776658192,
  7719472615821079694904732333912527190217998977709370935963839496810845507856,
  7719472615821079694904732333912527190218001898376353861804380545215030694160,
  7719472615821079694904732333912527190217998977709370935963839496810828730640,
  7719472615821079694904732333912527190217998977709370935963839496810828730640,
  7719472615821079694904732333912527190217998977709370935963838933860875309328,
  7719472615821079694904732333912527190217998977709370935963838933860875309328,
  7719472615821079694904732333912527190217998977709370935963838933862217486608,
  7719472615821079694904732333912527190217998977709370935963838933860875333904,
  7719472615821079694904732333912527190217998977709370935963838933860875309328,
  7719472615821079694904732333912527190217998977709370935963838933860875309328,
  7719472615821079694904732333912527190217998977709370935963838933860875309328,
  7719472615821079694904732333912527190217998977709370935963838933860875309328,
  7719472615821079694904732333912527190217998977709370935964343337019140804880,
  7719472615821079694904732333912527190217998977709370935964343337019140804880,
  7719472615821079694904732333912527190217998977709370935963838933861009527056,
  7719472615821079694904732333912527190217998977709370935963838933861009551632,
  7719472912380493033561770075249693147433936387717959583910136226000604827920,
  7719472912380493033561770075249693147433936387717959583910136226000604827920,
  7719472912380493033561770075249693147433936387717959583910136226000588050704,
  7719472912380493033561770075249693147433936387717959583910136226000588050704,
  7719472912380493033561770075249693147433936387717959583910136226000588050704,
  7719472912380493033561770075249693147433936387717959583910136226000588050704,
  7719472912380493033561770075249693147449887123667378574384981910725294362896,
  7720687619737528172788358592281453903929518518846480562418690514987340886288,
  7719472615821079694904732333912527190217998978660108886135010984983402713360,
  7719472615821079694904732333912527190217998978660108886135010984983402713360,
  7719472615821079694904732333912527190217998978660108886135010984983402713360,
  7719472615821079694904732333912527190217998978660108886146540200029471183120,
  7719472615821079694904732333912527190217998978660108886135013799733169819920,
  7719472615821079694904732333912527190217998978660108886135013799733169819920,
  7719472615821079694904732333912527190217998978660108886135013799733304037648,
  7719472615821079694904732333912527190218002872882752787255735197605550977296]
private def classify (a b : Row 6) : State :=
  ⟨((packed[a.val]! >>> (4*b.val)) % 16) % 14, Nat.mod_lt _ (by decide)⟩
private def terminal (s : State) : Nat :=
  if s.val ∈ [0, 7, 9, 11, 13] then 1 else 0
private def next (s : State) : List State := match s.val with
  | 0 => [0, 2, 3, 4, 5]
  | 2 => [6, 5]
  | 3 => [8]
  | 4 => [10]
  | 5 => [12]
  | 6 => [7, 4, 5]
  | 7 => [0, 3, 4, 5]
  | 8 => [9, 5]
  | 9 => [0, 4, 5]
  | 10 => [11]
  | 11 => [0, 5]
  | 12 => [13]
  | 13 => [0]
  | _ => []
private def certificate (a b : Row 6) : Prop :=
  ((if legal a b (blank 6) then 1 else 0) = terminal (classify a b)) ∧
  ((((rows 6).filter (legal a b)).map (classify b)).filter (· != (1 : State))) = next (classify a b)
private instance (a b : Row 6) : Decidable (certificate a b) := by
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
private theorem checkRow32 : ∀ b, certificate 32 b := by decide +kernel
private theorem checkRow33 : ∀ b, certificate 33 b := by decide +kernel
private theorem checkRow34 : ∀ b, certificate 34 b := by decide +kernel
private theorem checkRow35 : ∀ b, certificate 35 b := by decide +kernel
private theorem checkRow36 : ∀ b, certificate 36 b := by decide +kernel
private theorem checkRow37 : ∀ b, certificate 37 b := by decide +kernel
private theorem checkRow38 : ∀ b, certificate 38 b := by decide +kernel
private theorem checkRow39 : ∀ b, certificate 39 b := by decide +kernel
private theorem checkRow40 : ∀ b, certificate 40 b := by decide +kernel
private theorem checkRow41 : ∀ b, certificate 41 b := by decide +kernel
private theorem checkRow42 : ∀ b, certificate 42 b := by decide +kernel
private theorem checkRow43 : ∀ b, certificate 43 b := by decide +kernel
private theorem checkRow44 : ∀ b, certificate 44 b := by decide +kernel
private theorem checkRow45 : ∀ b, certificate 45 b := by decide +kernel
private theorem checkRow46 : ∀ b, certificate 46 b := by decide +kernel
private theorem checkRow47 : ∀ b, certificate 47 b := by decide +kernel
private theorem checkRow48 : ∀ b, certificate 48 b := by decide +kernel
private theorem checkRow49 : ∀ b, certificate 49 b := by decide +kernel
private theorem checkRow50 : ∀ b, certificate 50 b := by decide +kernel
private theorem checkRow51 : ∀ b, certificate 51 b := by decide +kernel
private theorem checkRow52 : ∀ b, certificate 52 b := by decide +kernel
private theorem checkRow53 : ∀ b, certificate 53 b := by decide +kernel
private theorem checkRow54 : ∀ b, certificate 54 b := by decide +kernel
private theorem checkRow55 : ∀ b, certificate 55 b := by decide +kernel
private theorem checkRow56 : ∀ b, certificate 56 b := by decide +kernel
private theorem checkRow57 : ∀ b, certificate 57 b := by decide +kernel
private theorem checkRow58 : ∀ b, certificate 58 b := by decide +kernel
private theorem checkRow59 : ∀ b, certificate 59 b := by decide +kernel
private theorem checkRow60 : ∀ b, certificate 60 b := by decide +kernel
private theorem checkRow61 : ∀ b, certificate 61 b := by decide +kernel
private theorem checkRow62 : ∀ b, certificate 62 b := by decide +kernel
private theorem checkRow63 : ∀ b, certificate 63 b := by decide +kernel
private theorem valid (a b : Row 6) : certificate a b :=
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
  | ⟨32, _⟩ => checkRow32 b
  | ⟨33, _⟩ => checkRow33 b
  | ⟨34, _⟩ => checkRow34 b
  | ⟨35, _⟩ => checkRow35 b
  | ⟨36, _⟩ => checkRow36 b
  | ⟨37, _⟩ => checkRow37 b
  | ⟨38, _⟩ => checkRow38 b
  | ⟨39, _⟩ => checkRow39 b
  | ⟨40, _⟩ => checkRow40 b
  | ⟨41, _⟩ => checkRow41 b
  | ⟨42, _⟩ => checkRow42 b
  | ⟨43, _⟩ => checkRow43 b
  | ⟨44, _⟩ => checkRow44 b
  | ⟨45, _⟩ => checkRow45 b
  | ⟨46, _⟩ => checkRow46 b
  | ⟨47, _⟩ => checkRow47 b
  | ⟨48, _⟩ => checkRow48 b
  | ⟨49, _⟩ => checkRow49 b
  | ⟨50, _⟩ => checkRow50 b
  | ⟨51, _⟩ => checkRow51 b
  | ⟨52, _⟩ => checkRow52 b
  | ⟨53, _⟩ => checkRow53 b
  | ⟨54, _⟩ => checkRow54 b
  | ⟨55, _⟩ => checkRow55 b
  | ⟨56, _⟩ => checkRow56 b
  | ⟨57, _⟩ => checkRow57 b
  | ⟨58, _⟩ => checkRow58 b
  | ⟨59, _⟩ => checkRow59 b
  | ⟨60, _⟩ => checkRow60 b
  | ⟨61, _⟩ => checkRow61 b
  | ⟨62, _⟩ => checkRow62 b
  | ⟨63, _⟩ => checkRow63 b
  | ⟨k+64, h⟩ => by omega

private def model : Boundary 6 State where
  classify := classify
  dead := 1
  terminal := terminal
  next := next
  dead_end := by decide
  dead_next := by decide
  valid := valid
private abbrev W := model.walk

private theorem start : ∀ s : State, W 13 s = W 12 s + 4 * W 9 s + W 8 s + 3 * W 7 s + 6 * W 6 s + 2 * W 4 s + 4 * W 3 s + W 0 s := by decide +kernel

private theorem allStates (n : Nat) (s : State) :
    W (n+13) s = W (n+12) s + 4 * W (n+9) s + W (n+8) s + 3 * W (n+7) s + 6 * W (n+6) s + 2 * W (n+4) s + 4 * W (n+3) s + W n s := by
  induction n generalizing s with
  | zero => simpa only [Nat.zero_add] using start s
  | succ n ih =>
    change sumAt (model.next s) (W (n+13)) = sumAt (model.next s) (W (n+12)) + 4 * sumAt (model.next s) (W (n+9)) + sumAt (model.next s) (W (n+8)) + 3 * sumAt (model.next s) (W (n+7)) + 6 * sumAt (model.next s) (W (n+6)) + 2 * sumAt (model.next s) (W (n+4)) + 4 * sumAt (model.next s) (W (n+3)) + sumAt (model.next s) (W n)
    generalize model.next s = xs
    induction xs with
    | nil => simp [sumAt]
    | cons x xs hx =>
      simp only [sumAt,List.map_cons,List.sum_cons] at *
      have step := ih x
      omega

/-- Recurrence for every height, starting with the empty array. -/
theorem recurrence (n : Nat) : count 6 (n+13) = count 6 (n+12) + 4 * count 6 (n+9) + count 6 (n+8) + 3 * count 6 (n+7) + 6 * count 6 (n+6) + 2 * count 6 (n+4) + 4 * count 6 (n+3) + count 6 n := by
  simp only [model.count_eq]
  exact allStates n _

private theorem startClass : classify (blank 6) (blank 6) = 0 := by decide

/-- The empty board is included at height zero. -/
theorem initial : (List.range 13).map (count 6) = [1, 1, 1, 5, 10, 18, 32, 62, 118, 227, 439, 839, 1592] := by
  have h : count 6 = fun n => W n 0 := by
    funext n
    exact (model.count_eq n).trans (congrArg (W n) startClass)
  rw [h]
  decide +kernel

#print axioms recurrence
#print axioms initial
end SixColumnBoards
