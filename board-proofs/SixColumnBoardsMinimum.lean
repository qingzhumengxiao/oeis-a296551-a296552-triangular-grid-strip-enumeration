import SixColumnBoards

namespace SixColumnBoards
open Strip
set_option maxHeartbeats 0
set_option maxRecDepth 16000
private def term (n : Nat) : Rat := (count 6 n : Rat)
private theorem step (n : Nat) : term (n+13) = term (n+12) + 4 * term (n+9) + term (n+8) + 3 * term (n+7) + 6 * term (n+6) + 2 * term (n+4) + 4 * term (n+3) + term n := by
  unfold term
  exact_mod_cast recurrence n

private def combination (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Rat) (n : Nat) :=
  p0 * term n + p1 * term (n+1) + p2 * term (n+2) + p3 * term (n+3) + p4 * term (n+4) + p5 * term (n+5) + p6 * term (n+6) + p7 * term (n+7) + p8 * term (n+8) + p9 * term (n+9) + p10 * term (n+10) + p11 * term (n+11) + p12 * term (n+12)

private def follows (f : Nat → Rat) := ∀ n, f (n+13) = f (n+12) + 4 * f (n+9) + f (n+8) + 3 * f (n+7) + 6 * f (n+6) + 2 * f (n+4) + 4 * f (n+3) + f n
private theorem follows_shift (t : Nat) : follows (fun n => term (n+t)) := by
  have comm : (fun n => term (n+t)) = (fun n => term (t+n)) := by
    funext n; rw [Nat.add_comm n t]
  rw [comm]
  intro n
  simpa only [Nat.add_assoc] using step (t+n)
private theorem follows_scale (u : Rat) {f : Nat → Rat} (hf : follows f) :
    follows (fun n => u * f n) := by
  intro n
  change u * f (n+13) = (u * f (n+12)) + 4 * (u * f (n+9)) + (u * f (n+8)) + 3 * (u * f (n+7)) + 6 * (u * f (n+6)) + 2 * (u * f (n+4)) + 4 * (u * f (n+3)) + (u * f n)
  rw [hf n]
  grind
private theorem follows_add {f g : Nat → Rat} (hf : follows f) (hg : follows g) :
    follows (fun n => f n + g n) := by
  intro n
  change f (n+13) + g (n+13) = (f (n+12) + g (n+12)) + 4 * (f (n+9) + g (n+9)) + (f (n+8) + g (n+8)) + 3 * (f (n+7) + g (n+7)) + 6 * (f (n+6) + g (n+6)) + 2 * (f (n+4) + g (n+4)) + 4 * (f (n+3) + g (n+3)) + (f n + g n)
  rw [hf n,hg n]
  grind

private theorem combination_step (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Rat) (n : Nat) :
    combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 (n+13) = combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 (n+12) + 4 * combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 (n+9) + combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 (n+8) + 3 * combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 (n+7) + 6 * combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 (n+6) + 2 * combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 (n+4) + 4 * combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 (n+3) + combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 n := by
  exact (follows_add (follows_add (follows_add (follows_add (follows_add (follows_add (follows_add (follows_add (follows_add (follows_add (follows_add (follows_add (follows_scale p0 (follows_shift 0)) (follows_scale p1 (follows_shift 1))) (follows_scale p2 (follows_shift 2))) (follows_scale p3 (follows_shift 3))) (follows_scale p4 (follows_shift 4))) (follows_scale p5 (follows_shift 5))) (follows_scale p6 (follows_shift 6))) (follows_scale p7 (follows_shift 7))) (follows_scale p8 (follows_shift 8))) (follows_scale p9 (follows_shift 9))) (follows_scale p10 (follows_shift 10))) (follows_scale p11 (follows_shift 11))) (follows_scale p12 (follows_shift 12))) n

private theorem propagate (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Rat) (N : Nat)
    (tail : ∀ n, N ≤ n → combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 n = 0) :
    ∀ n, combination p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 n = 0 := by
  induction N with
  | zero => exact fun n => tail n (Nat.zero_le n)
  | succ m ih =>
    apply ih
    intro n hn
    by_cases he : n = m
    · subst n
      have h := combination_step p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 m
      rw [tail _ (by omega), tail _ (by omega), tail _ (by omega), tail _ (by omega), tail _ (by omega), tail _ (by omega), tail _ (by omega), tail _ (by omega)] at h
      grind
    · exact tail n (by omega)

private theorem val0 : count 6 0 = 1 := by
  have proj (f : Nat → Nat) (h : (List.range 13).map f = [1, 1, 1, 5, 10, 18, 32, 62, 118, 227, 439, 839, 1592]) : f 0 = 1 := congrArg (fun ys : List Nat => ys[0]!) h
  exact proj (count 6) initial
private theorem val1 : count 6 1 = 1 := by
  have proj (f : Nat → Nat) (h : (List.range 13).map f = [1, 1, 1, 5, 10, 18, 32, 62, 118, 227, 439, 839, 1592]) : f 1 = 1 := congrArg (fun ys : List Nat => ys[1]!) h
  exact proj (count 6) initial
private theorem val2 : count 6 2 = 1 := by
  have proj (f : Nat → Nat) (h : (List.range 13).map f = [1, 1, 1, 5, 10, 18, 32, 62, 118, 227, 439, 839, 1592]) : f 2 = 1 := congrArg (fun ys : List Nat => ys[2]!) h
  exact proj (count 6) initial
private theorem val3 : count 6 3 = 5 := by
  have proj (f : Nat → Nat) (h : (List.range 13).map f = [1, 1, 1, 5, 10, 18, 32, 62, 118, 227, 439, 839, 1592]) : f 3 = 5 := congrArg (fun ys : List Nat => ys[3]!) h
  exact proj (count 6) initial
private theorem val4 : count 6 4 = 10 := by
  have proj (f : Nat → Nat) (h : (List.range 13).map f = [1, 1, 1, 5, 10, 18, 32, 62, 118, 227, 439, 839, 1592]) : f 4 = 10 := congrArg (fun ys : List Nat => ys[4]!) h
  exact proj (count 6) initial
private theorem val5 : count 6 5 = 18 := by
  have proj (f : Nat → Nat) (h : (List.range 13).map f = [1, 1, 1, 5, 10, 18, 32, 62, 118, 227, 439, 839, 1592]) : f 5 = 18 := congrArg (fun ys : List Nat => ys[5]!) h
  exact proj (count 6) initial
private theorem val6 : count 6 6 = 32 := by
  have proj (f : Nat → Nat) (h : (List.range 13).map f = [1, 1, 1, 5, 10, 18, 32, 62, 118, 227, 439, 839, 1592]) : f 6 = 32 := congrArg (fun ys : List Nat => ys[6]!) h
  exact proj (count 6) initial
private theorem val7 : count 6 7 = 62 := by
  have proj (f : Nat → Nat) (h : (List.range 13).map f = [1, 1, 1, 5, 10, 18, 32, 62, 118, 227, 439, 839, 1592]) : f 7 = 62 := congrArg (fun ys : List Nat => ys[7]!) h
  exact proj (count 6) initial
private theorem val8 : count 6 8 = 118 := by
  have proj (f : Nat → Nat) (h : (List.range 13).map f = [1, 1, 1, 5, 10, 18, 32, 62, 118, 227, 439, 839, 1592]) : f 8 = 118 := congrArg (fun ys : List Nat => ys[8]!) h
  exact proj (count 6) initial
private theorem val9 : count 6 9 = 227 := by
  have proj (f : Nat → Nat) (h : (List.range 13).map f = [1, 1, 1, 5, 10, 18, 32, 62, 118, 227, 439, 839, 1592]) : f 9 = 227 := congrArg (fun ys : List Nat => ys[9]!) h
  exact proj (count 6) initial
private theorem val10 : count 6 10 = 439 := by
  have proj (f : Nat → Nat) (h : (List.range 13).map f = [1, 1, 1, 5, 10, 18, 32, 62, 118, 227, 439, 839, 1592]) : f 10 = 439 := congrArg (fun ys : List Nat => ys[10]!) h
  exact proj (count 6) initial
private theorem val11 : count 6 11 = 839 := by
  have proj (f : Nat → Nat) (h : (List.range 13).map f = [1, 1, 1, 5, 10, 18, 32, 62, 118, 227, 439, 839, 1592]) : f 11 = 839 := congrArg (fun ys : List Nat => ys[11]!) h
  exact proj (count 6) initial
private theorem val12 : count 6 12 = 1592 := by
  have proj (f : Nat → Nat) (h : (List.range 13).map f = [1, 1, 1, 5, 10, 18, 32, 62, 118, 227, 439, 839, 1592]) : f 12 = 1592 := congrArg (fun ys : List Nat => ys[12]!) h
  exact proj (count 6) initial
private theorem val13 : count 6 13 = 3037 := by
  simpa only [Nat.reduceAdd,val12,val9,val8,val7,val6,val4,val3,val0] using recurrence 0
private theorem val14 : count 6 14 = 5823 := by
  simpa only [Nat.reduceAdd,val13,val10,val9,val8,val7,val5,val4,val1] using recurrence 1
private theorem val15 : count 6 15 = 11144 := by
  simpa only [Nat.reduceAdd,val14,val11,val10,val9,val8,val6,val5,val2] using recurrence 2
private theorem val16 : count 6 16 = 21287 := by
  simpa only [Nat.reduceAdd,val15,val12,val11,val10,val9,val7,val6,val3] using recurrence 3
private theorem val17 : count 6 17 = 40672 := by
  simpa only [Nat.reduceAdd,val16,val13,val12,val11,val10,val8,val7,val4] using recurrence 4
private theorem val18 : count 6 18 = 77755 := by
  simpa only [Nat.reduceAdd,val17,val14,val13,val12,val11,val9,val8,val5] using recurrence 5
private theorem val19 : count 6 19 = 148635 := by
  simpa only [Nat.reduceAdd,val18,val15,val14,val13,val12,val10,val9,val6] using recurrence 6
private theorem val20 : count 6 20 = 284114 := by
  simpa only [Nat.reduceAdd,val19,val16,val15,val14,val13,val11,val10,val7] using recurrence 7
private theorem val21 : count 6 21 = 543117 := by
  simpa only [Nat.reduceAdd,val20,val17,val16,val15,val14,val12,val11,val8] using recurrence 8
private theorem val22 : count 6 22 = 1038203 := by
  simpa only [Nat.reduceAdd,val21,val18,val17,val16,val15,val13,val12,val9] using recurrence 9
private theorem val23 : count 6 23 = 1984469 := by
  simpa only [Nat.reduceAdd,val22,val19,val18,val17,val16,val14,val13,val10] using recurrence 10
private theorem val24 : count 6 24 = 3793276 := by
  simpa only [Nat.reduceAdd,val23,val20,val19,val18,val17,val15,val14,val11] using recurrence 11

/-- No nonzero rational relation of order less than 13 holds on any tail. -/
theorem eventual_shift_independence (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Rat) (N : Nat)
    (tail : ∀ n, N ≤ n → p0 * (count 6 n : Rat) + p1 * (count 6 (n+1) : Rat) + p2 * (count 6 (n+2) : Rat) + p3 * (count 6 (n+3) : Rat) + p4 * (count 6 (n+4) : Rat) + p5 * (count 6 (n+5) : Rat) + p6 * (count 6 (n+6) : Rat) + p7 * (count 6 (n+7) : Rat) + p8 * (count 6 (n+8) : Rat) + p9 * (count 6 (n+9) : Rat) + p10 * (count 6 (n+10) : Rat) + p11 * (count 6 (n+11) : Rat) + p12 * (count 6 (n+12) : Rat) = 0) :
    p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ p3 = 0 ∧ p4 = 0 ∧ p5 = 0 ∧ p6 = 0 ∧ p7 = 0 ∧ p8 = 0 ∧ p9 = 0 ∧ p10 = 0 ∧ p11 = 0 ∧ p12 = 0 := by
  have allZero := propagate p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 N tail
  have eq0 := allZero 0
  simp only [combination,term,Nat.reduceAdd,val0,val1,val2,val3,val4,val5,val6,val7,val8,val9,val10,val11,val12] at eq0
  have eq1 := allZero 1
  simp only [combination,term,Nat.reduceAdd,val1,val2,val3,val4,val5,val6,val7,val8,val9,val10,val11,val12,val13] at eq1
  have eq2 := allZero 2
  simp only [combination,term,Nat.reduceAdd,val2,val3,val4,val5,val6,val7,val8,val9,val10,val11,val12,val13,val14] at eq2
  have eq3 := allZero 3
  simp only [combination,term,Nat.reduceAdd,val3,val4,val5,val6,val7,val8,val9,val10,val11,val12,val13,val14,val15] at eq3
  have eq4 := allZero 4
  simp only [combination,term,Nat.reduceAdd,val4,val5,val6,val7,val8,val9,val10,val11,val12,val13,val14,val15,val16] at eq4
  have eq5 := allZero 5
  simp only [combination,term,Nat.reduceAdd,val5,val6,val7,val8,val9,val10,val11,val12,val13,val14,val15,val16,val17] at eq5
  have eq6 := allZero 6
  simp only [combination,term,Nat.reduceAdd,val6,val7,val8,val9,val10,val11,val12,val13,val14,val15,val16,val17,val18] at eq6
  have eq7 := allZero 7
  simp only [combination,term,Nat.reduceAdd,val7,val8,val9,val10,val11,val12,val13,val14,val15,val16,val17,val18,val19] at eq7
  have eq8 := allZero 8
  simp only [combination,term,Nat.reduceAdd,val8,val9,val10,val11,val12,val13,val14,val15,val16,val17,val18,val19,val20] at eq8
  have eq9 := allZero 9
  simp only [combination,term,Nat.reduceAdd,val9,val10,val11,val12,val13,val14,val15,val16,val17,val18,val19,val20,val21] at eq9
  have eq10 := allZero 10
  simp only [combination,term,Nat.reduceAdd,val10,val11,val12,val13,val14,val15,val16,val17,val18,val19,val20,val21,val22] at eq10
  have eq11 := allZero 11
  simp only [combination,term,Nat.reduceAdd,val11,val12,val13,val14,val15,val16,val17,val18,val19,val20,val21,val22,val23] at eq11
  have eq12 := allZero 12
  simp only [combination,term,Nat.reduceAdd,val12,val13,val14,val15,val16,val17,val18,val19,val20,val21,val22,val23,val24] at eq12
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
  | 3 => 4
  | 4 => 5
  | 5 => 4
  | 6 => 9
  | 7 => 6
  | 8 => 2
  | 9 => 6
  | 10 => 4
  | 12 => 1
  | 13 => 1
  | _ => 0

private theorem coefficientsOf (f : Nat → Nat)
    (rec : ∀ n, f (n+13) = f (n+12) + 4 * f (n+9) + f (n+8) + 3 * f (n+7) + 6 * f (n+6) + 2 * f (n+4) + 4 * f (n+3) + f n)
    (v1 : f 1 = 1) (v2 : f 2 = 1) (v3 : f 3 = 5) (v4 : f 4 = 10) (v5 : f 5 = 18) (v6 : f 6 = 32) (v7 : f 7 = 62) (v8 : f 8 = 118) (v9 : f 9 = 227) (v10 : f 10 = 439) (v11 : f 11 = 839) (v12 : f 12 = 1592) (v13 : f 13 = 3037) (n : Nat) :
    positiveOf f n = shiftedOf f 1 n + 4 * shiftedOf f 4 n + shiftedOf f 5 n + 3 * shiftedOf f 6 n + 6 * shiftedOf f 7 n + 2 * shiftedOf f 9 n + 4 * shiftedOf f 10 n + shiftedOf f 13 n + numerator n := by
  match n with
  | 0 =>
    change 0 = 0 + 4 * 0 + 0 + 3 * 0 + 6 * 0 + 2 * 0 + 4 * 0 + 0 + 0
    rfl
  | 1 =>
    change f 1 = 0 + 4 * 0 + 0 + 3 * 0 + 6 * 0 + 2 * 0 + 4 * 0 + 0 + 1
    rw [v1] <;> rfl
  | 2 =>
    change f 2 = f 1 + 4 * 0 + 0 + 3 * 0 + 6 * 0 + 2 * 0 + 4 * 0 + 0 + 0
    rw [v2,v1] <;> rfl
  | 3 =>
    change f 3 = f 2 + 4 * 0 + 0 + 3 * 0 + 6 * 0 + 2 * 0 + 4 * 0 + 0 + 4
    rw [v3,v2] <;> rfl
  | 4 =>
    change f 4 = f 3 + 4 * 0 + 0 + 3 * 0 + 6 * 0 + 2 * 0 + 4 * 0 + 0 + 5
    rw [v4,v3] <;> rfl
  | 5 =>
    change f 5 = f 4 + 4 * f 1 + 0 + 3 * 0 + 6 * 0 + 2 * 0 + 4 * 0 + 0 + 4
    rw [v5,v4,v1] <;> rfl
  | 6 =>
    change f 6 = f 5 + 4 * f 2 + f 1 + 3 * 0 + 6 * 0 + 2 * 0 + 4 * 0 + 0 + 9
    rw [v6,v5,v2,v1] <;> rfl
  | 7 =>
    change f 7 = f 6 + 4 * f 3 + f 2 + 3 * f 1 + 6 * 0 + 2 * 0 + 4 * 0 + 0 + 6
    rw [v7,v6,v3,v2,v1] <;> rfl
  | 8 =>
    change f 8 = f 7 + 4 * f 4 + f 3 + 3 * f 2 + 6 * f 1 + 2 * 0 + 4 * 0 + 0 + 2
    rw [v8,v7,v4,v3,v2,v1] <;> rfl
  | 9 =>
    change f 9 = f 8 + 4 * f 5 + f 4 + 3 * f 3 + 6 * f 2 + 2 * 0 + 4 * 0 + 0 + 6
    rw [v9,v8,v5,v4,v3,v2] <;> rfl
  | 10 =>
    change f 10 = f 9 + 4 * f 6 + f 5 + 3 * f 4 + 6 * f 3 + 2 * f 1 + 4 * 0 + 0 + 4
    rw [v10,v9,v6,v5,v4,v3,v1] <;> rfl
  | 11 =>
    change f 11 = f 10 + 4 * f 7 + f 6 + 3 * f 5 + 6 * f 4 + 2 * f 2 + 4 * f 1 + 0 + 0
    rw [v11,v10,v7,v6,v5,v4,v2,v1] <;> rfl
  | 12 =>
    change f 12 = f 11 + 4 * f 8 + f 7 + 3 * f 6 + 6 * f 5 + 2 * f 3 + 4 * f 2 + 0 + 1
    rw [v12,v11,v8,v7,v6,v5,v3,v2] <;> rfl
  | 13 =>
    change f 13 = f 12 + 4 * f 9 + f 8 + 3 * f 7 + 6 * f 6 + 2 * f 4 + 4 * f 3 + 0 + 1
    rw [v13,v12,v9,v8,v7,v6,v4,v3] <;> rfl
  | n+14 =>
    simp only [positiveOf,shiftedOf,numerator,Nat.add_zero]
    exact rec (n+1)

/-- Coefficient identity Q(x) F(x) = P(x) for the actual positive-height boards. -/
theorem generating_function_coefficients (n : Nat) :
    positiveOf (count 6) n = shiftedOf (count 6) 1 n + 4 * shiftedOf (count 6) 4 n + shiftedOf (count 6) 5 n + 3 * shiftedOf (count 6) 6 n + 6 * shiftedOf (count 6) 7 n + 2 * shiftedOf (count 6) 9 n + 4 * shiftedOf (count 6) 10 n + shiftedOf (count 6) 13 n + numerator n :=
  coefficientsOf (count 6) recurrence val1 val2 val3 val4 val5 val6 val7 val8 val9 val10 val11 val12 val13 n

#print axioms eventual_shift_independence
#print axioms generating_function_coefficients
end SixColumnBoards
