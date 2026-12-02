import FiveColumnBoards

namespace FiveColumnBoards
open Strip
set_option maxHeartbeats 0
set_option maxRecDepth 16000
private def term (n : Nat) : Rat := (count 5 n : Rat)
private theorem step (n : Nat) : term (n+10) = term (n+9) + 3 * term (n+6) + term (n+4) + 3 * term (n+3) + term n := by
  unfold term
  exact_mod_cast recurrence n

private def combination (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Rat) (n : Nat) :=
  p0 * term n + p1 * term (n+1) + p2 * term (n+2) + p3 * term (n+3) + p4 * term (n+4) + p5 * term (n+5) + p6 * term (n+6) + p7 * term (n+7) + p8 * term (n+8) + p9 * term (n+9)

private def follows (f : Nat → Rat) := ∀ n, f (n+10) = f (n+9) + 3 * f (n+6) + f (n+4) + 3 * f (n+3) + f n
private theorem follows_shift (t : Nat) : follows (fun n => term (n+t)) := by
  have comm : (fun n => term (n+t)) = (fun n => term (t+n)) := by
    funext n; rw [Nat.add_comm n t]
  rw [comm]
  intro n
  simpa only [Nat.add_assoc] using step (t+n)
private theorem follows_scale (u : Rat) {f : Nat → Rat} (hf : follows f) :
    follows (fun n => u * f n) := by
  intro n
  change u * f (n+10) = (u * f (n+9)) + 3 * (u * f (n+6)) + (u * f (n+4)) + 3 * (u * f (n+3)) + (u * f n)
  rw [hf n]
  grind
private theorem follows_add {f g : Nat → Rat} (hf : follows f) (hg : follows g) :
    follows (fun n => f n + g n) := by
  intro n
  change f (n+10) + g (n+10) = (f (n+9) + g (n+9)) + 3 * (f (n+6) + g (n+6)) + (f (n+4) + g (n+4)) + 3 * (f (n+3) + g (n+3)) + (f n + g n)
  rw [hf n,hg n]
  grind

private theorem combination_step (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Rat) (n : Nat) :
    combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 (n+10) = combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 (n+9) + 3 * combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 (n+6) + combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 (n+4) + 3 * combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 (n+3) + combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 n := by
  exact (follows_add (follows_add (follows_add (follows_add (follows_add (follows_add (follows_add (follows_add (follows_add (follows_scale p0 (follows_shift 0)) (follows_scale p1 (follows_shift 1))) (follows_scale p2 (follows_shift 2))) (follows_scale p3 (follows_shift 3))) (follows_scale p4 (follows_shift 4))) (follows_scale p5 (follows_shift 5))) (follows_scale p6 (follows_shift 6))) (follows_scale p7 (follows_shift 7))) (follows_scale p8 (follows_shift 8))) (follows_scale p9 (follows_shift 9))) n

private theorem propagate (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Rat) (N : Nat)
    (tail : ∀ n, N ≤ n → combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 n = 0) :
    ∀ n, combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 n = 0 := by
  induction N with
  | zero => exact fun n => tail n (Nat.zero_le n)
  | succ m ih =>
    apply ih
    intro n hn
    by_cases he : n = m
    · subst n
      have h := combination_step p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 m
      rw [tail _ (by omega), tail _ (by omega), tail _ (by omega), tail _ (by omega), tail _ (by omega)] at h
      grind
    · exact tail n (by omega)

private theorem val0 : count 5 0 = 1 := by
  have proj (f : Nat → Nat) (h : (List.range 10).map f = [1, 1, 1, 4, 7, 11, 18, 34, 59, 100]) : f 0 = 1 := congrArg (fun ys : List Nat => ys[0]!) h
  exact proj (count 5) initial
private theorem val1 : count 5 1 = 1 := by
  have proj (f : Nat → Nat) (h : (List.range 10).map f = [1, 1, 1, 4, 7, 11, 18, 34, 59, 100]) : f 1 = 1 := congrArg (fun ys : List Nat => ys[1]!) h
  exact proj (count 5) initial
private theorem val2 : count 5 2 = 1 := by
  have proj (f : Nat → Nat) (h : (List.range 10).map f = [1, 1, 1, 4, 7, 11, 18, 34, 59, 100]) : f 2 = 1 := congrArg (fun ys : List Nat => ys[2]!) h
  exact proj (count 5) initial
private theorem val3 : count 5 3 = 4 := by
  have proj (f : Nat → Nat) (h : (List.range 10).map f = [1, 1, 1, 4, 7, 11, 18, 34, 59, 100]) : f 3 = 4 := congrArg (fun ys : List Nat => ys[3]!) h
  exact proj (count 5) initial
private theorem val4 : count 5 4 = 7 := by
  have proj (f : Nat → Nat) (h : (List.range 10).map f = [1, 1, 1, 4, 7, 11, 18, 34, 59, 100]) : f 4 = 7 := congrArg (fun ys : List Nat => ys[4]!) h
  exact proj (count 5) initial
private theorem val5 : count 5 5 = 11 := by
  have proj (f : Nat → Nat) (h : (List.range 10).map f = [1, 1, 1, 4, 7, 11, 18, 34, 59, 100]) : f 5 = 11 := congrArg (fun ys : List Nat => ys[5]!) h
  exact proj (count 5) initial
private theorem val6 : count 5 6 = 18 := by
  have proj (f : Nat → Nat) (h : (List.range 10).map f = [1, 1, 1, 4, 7, 11, 18, 34, 59, 100]) : f 6 = 18 := congrArg (fun ys : List Nat => ys[6]!) h
  exact proj (count 5) initial
private theorem val7 : count 5 7 = 34 := by
  have proj (f : Nat → Nat) (h : (List.range 10).map f = [1, 1, 1, 4, 7, 11, 18, 34, 59, 100]) : f 7 = 34 := congrArg (fun ys : List Nat => ys[7]!) h
  exact proj (count 5) initial
private theorem val8 : count 5 8 = 59 := by
  have proj (f : Nat → Nat) (h : (List.range 10).map f = [1, 1, 1, 4, 7, 11, 18, 34, 59, 100]) : f 8 = 59 := congrArg (fun ys : List Nat => ys[8]!) h
  exact proj (count 5) initial
private theorem val9 : count 5 9 = 100 := by
  have proj (f : Nat → Nat) (h : (List.range 10).map f = [1, 1, 1, 4, 7, 11, 18, 34, 59, 100]) : f 9 = 100 := congrArg (fun ys : List Nat => ys[9]!) h
  exact proj (count 5) initial
private theorem val10 : count 5 10 = 174 := by
  simpa only [Nat.reduceAdd,val9,val6,val4,val3,val0] using recurrence 0
private theorem val11 : count 5 11 = 309 := by
  simpa only [Nat.reduceAdd,val10,val7,val5,val4,val1] using recurrence 1
private theorem val12 : count 5 12 = 538 := by
  simpa only [Nat.reduceAdd,val11,val8,val6,val5,val2] using recurrence 2
private theorem val13 : count 5 13 = 930 := by
  simpa only [Nat.reduceAdd,val12,val9,val7,val6,val3] using recurrence 3
private theorem val14 : count 5 14 = 1620 := by
  simpa only [Nat.reduceAdd,val13,val10,val8,val7,val4] using recurrence 4
private theorem val15 : count 5 15 = 2835 := by
  simpa only [Nat.reduceAdd,val14,val11,val9,val8,val5] using recurrence 5
private theorem val16 : count 5 16 = 4941 := by
  simpa only [Nat.reduceAdd,val15,val12,val10,val9,val6] using recurrence 6
private theorem val17 : count 5 17 = 8596 := by
  simpa only [Nat.reduceAdd,val16,val13,val11,val10,val7] using recurrence 7
private theorem val18 : count 5 18 = 14980 := by
  simpa only [Nat.reduceAdd,val17,val14,val12,val11,val8] using recurrence 8

/-- No nonzero rational relation of order less than 10 holds on any tail. -/
theorem eventual_shift_independence (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Rat) (N : Nat)
    (tail : ∀ n, N ≤ n → p0 * (count 5 n : Rat) + p1 * (count 5 (n+1) : Rat) + p2 * (count 5 (n+2) : Rat) + p3 * (count 5 (n+3) : Rat) + p4 * (count 5 (n+4) : Rat) + p5 * (count 5 (n+5) : Rat) + p6 * (count 5 (n+6) : Rat) + p7 * (count 5 (n+7) : Rat) + p8 * (count 5 (n+8) : Rat) + p9 * (count 5 (n+9) : Rat) = 0) :
    p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ p3 = 0 ∧ p4 = 0 ∧ p5 = 0 ∧ p6 = 0 ∧ p7 = 0 ∧ p8 = 0 ∧ p9 = 0 := by
  have allZero := propagate p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 N tail
  have eq0 := allZero 0
  simp only [combination,term,Nat.reduceAdd,val0,val1,val2,val3,val4,val5,val6,val7,val8,val9] at eq0
  have eq1 := allZero 1
  simp only [combination,term,Nat.reduceAdd,val1,val2,val3,val4,val5,val6,val7,val8,val9,val10] at eq1
  have eq2 := allZero 2
  simp only [combination,term,Nat.reduceAdd,val2,val3,val4,val5,val6,val7,val8,val9,val10,val11] at eq2
  have eq3 := allZero 3
  simp only [combination,term,Nat.reduceAdd,val3,val4,val5,val6,val7,val8,val9,val10,val11,val12] at eq3
  have eq4 := allZero 4
  simp only [combination,term,Nat.reduceAdd,val4,val5,val6,val7,val8,val9,val10,val11,val12,val13] at eq4
  have eq5 := allZero 5
  simp only [combination,term,Nat.reduceAdd,val5,val6,val7,val8,val9,val10,val11,val12,val13,val14] at eq5
  have eq6 := allZero 6
  simp only [combination,term,Nat.reduceAdd,val6,val7,val8,val9,val10,val11,val12,val13,val14,val15] at eq6
  have eq7 := allZero 7
  simp only [combination,term,Nat.reduceAdd,val7,val8,val9,val10,val11,val12,val13,val14,val15,val16] at eq7
  have eq8 := allZero 8
  simp only [combination,term,Nat.reduceAdd,val8,val9,val10,val11,val12,val13,val14,val15,val16,val17] at eq8
  have eq9 := allZero 9
  simp only [combination,term,Nat.reduceAdd,val9,val10,val11,val12,val13,val14,val15,val16,val17,val18] at eq9
  grind

/-- The sequence of positive heights, with zero constant coefficient. -/
def positiveOf (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f (n+1)

/-- Coefficient of x^n in x^d times the positive-height generating function. -/
def shiftedOf (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => positiveOf f n
  | _+1, 0 => 0
  | d+1, n+1 => shiftedOf f d n

def numerator : Nat → Nat
  | 1 => 1
  | 3 => 3
  | 4 => 3
  | 5 => 1
  | 6 => 4
  | 7 => 3
  | 9 => 1
  | 10 => 1
  | _ => 0

private theorem coefficientsOf (f : Nat → Nat)
    (rec : ∀ n, f (n+10) = f (n+9) + 3 * f (n+6) + f (n+4) + 3 * f (n+3) + f n)
    (v1 : f 1 = 1) (v2 : f 2 = 1) (v3 : f 3 = 4) (v4 : f 4 = 7) (v5 : f 5 = 11) (v6 : f 6 = 18) (v7 : f 7 = 34) (v8 : f 8 = 59) (v9 : f 9 = 100) (v10 : f 10 = 174) (n : Nat) :
    positiveOf f n = shiftedOf f 1 n + 3 * shiftedOf f 4 n + shiftedOf f 6 n + 3 * shiftedOf f 7 n + shiftedOf f 10 n + numerator n := by
  match n with
  | 0 =>
    change 0 = 0 + 3 * 0 + 0 + 3 * 0 + 0 + 0
    rfl
  | 1 =>
    change f 1 = 0 + 3 * 0 + 0 + 3 * 0 + 0 + 1
    rw [v1] <;> rfl
  | 2 =>
    change f 2 = f 1 + 3 * 0 + 0 + 3 * 0 + 0 + 0
    rw [v2,v1] <;> rfl
  | 3 =>
    change f 3 = f 2 + 3 * 0 + 0 + 3 * 0 + 0 + 3
    rw [v3,v2] <;> rfl
  | 4 =>
    change f 4 = f 3 + 3 * 0 + 0 + 3 * 0 + 0 + 3
    rw [v4,v3] <;> rfl
  | 5 =>
    change f 5 = f 4 + 3 * f 1 + 0 + 3 * 0 + 0 + 1
    rw [v5,v4,v1] <;> rfl
  | 6 =>
    change f 6 = f 5 + 3 * f 2 + 0 + 3 * 0 + 0 + 4
    rw [v6,v5,v2] <;> rfl
  | 7 =>
    change f 7 = f 6 + 3 * f 3 + f 1 + 3 * 0 + 0 + 3
    rw [v7,v6,v3,v1] <;> rfl
  | 8 =>
    change f 8 = f 7 + 3 * f 4 + f 2 + 3 * f 1 + 0 + 0
    rw [v8,v7,v4,v2,v1] <;> rfl
  | 9 =>
    change f 9 = f 8 + 3 * f 5 + f 3 + 3 * f 2 + 0 + 1
    rw [v9,v8,v5,v3,v2] <;> rfl
  | 10 =>
    change f 10 = f 9 + 3 * f 6 + f 4 + 3 * f 3 + 0 + 1
    rw [v10,v9,v6,v4,v3] <;> rfl
  | n+11 =>
    simp only [positiveOf,shiftedOf,numerator,Nat.add_zero]
    exact rec (n+1)

/-- Coefficient identity Q(x) F(x) = P(x) for the actual positive-height boards. -/
theorem generating_function_coefficients (n : Nat) :
    positiveOf (count 5) n = shiftedOf (count 5) 1 n + 3 * shiftedOf (count 5) 4 n + shiftedOf (count 5) 6 n + 3 * shiftedOf (count 5) 7 n + shiftedOf (count 5) 10 n + numerator n :=
  coefficientsOf (count 5) recurrence val1 val2 val3 val4 val5 val6 val7 val8 val9 val10 n

#print axioms eventual_shift_independence
#print axioms generating_function_coefficients
end FiveColumnBoards
