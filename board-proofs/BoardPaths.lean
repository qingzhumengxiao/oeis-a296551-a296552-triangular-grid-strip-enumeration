import Std

/-! Converting the literal binary-board enumeration to a finite boundary recursion. -/
namespace Strip

def bitsAt (r j : Nat) := (r >>> j) % 2
def before (r j : Nat) := if j = 0 then 0 else bitsAt r (j-1)

/-- The four neighbours on the two coordinate axes and the two neighbours on
the northeast/southwest diagonal. All positions outside the strip are zero. -/
def legal {w : Nat} (a b c : Fin (2^w)) : Bool :=
  (List.range w).all fun j =>
    if bitsAt b.val j = 0 then true else
    let degree := before b.val j + bitsAt b.val (j+1) + bitsAt a.val j +
      bitsAt a.val (j+1) + bitsAt c.val j + before c.val j
    degree == 3 || degree == 6

abbrev Row (w : Nat) := Fin (2^w)
def blank (w : Nat) : Row w := ⟨0,Nat.two_pow_pos w⟩
def rows (w : Nat) := List.finRange (2^w)
def boards (w : Nat) : Nat → List (List (Row w))
  | 0 => [[]]
  | n+1 => (rows w).flatMap fun r => (boards w n).map (r :: ·)

def legalFrom {w : Nat} (a b : Row w) : List (Row w) → Bool
  | [] => legal a b (blank w)
  | c::cs => legal a b c && legalFrom b c cs

/-- Count of all legal arrays at their actual row positions. -/
def count (w n : Nat) := (boards w n).countP (legalFrom (blank w) (blank w))

theorem allBoards {w : Nat} (n : Nat) (x : List (Row w)) :
    x ∈ boards w n ↔ x.length = n := by
  induction n generalizing x with
  | zero => cases x <;> simp [boards]
  | succ n ih =>
    cases x with
    | nil => simp [boards,List.mem_flatMap,List.mem_map]
    | cons h t => simp [boards,List.mem_flatMap,List.mem_map,rows,ih]

theorem distinctBoards (w n : Nat) : (boards w n).Nodup := by
  induction n with
  | zero => simp [boards]
  | succ n ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro r _; exact ih.map (r :: ·) (by intro x y h e; exact h (List.cons.inj e).2)
    · apply (List.nodup_finRange (2^w)).imp
      intro r s hrs x hx y hy hxy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact hrs (List.cons.inj hxy).1

def sumAt (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem countBlocks (xs : List α) (chunks : α → List β) (ok : β → Bool) :
    (xs.flatMap chunks).countP ok = sumAt xs (fun x => (chunks x).countP ok) := by
  induction xs with
  | nil => simp [sumAt]
  | cons x xs ih => simp [sumAt,List.flatMap_cons,ih]

private theorem filter_sum (xs : List α) (p : α → Bool) (f : α → Nat) :
    sumAt (xs.filter p) f = sumAt xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : p x <;> simp [e,sumAt] at *
    all_goals exact ih

private theorem sumAt_map (xs : List α) (f : α → β) (g : β → Nat) :
    sumAt (xs.map f) g = sumAt xs (fun x => g (f x)) := by
  simp [sumAt,List.map_map,Function.comp_def]

structure Boundary (w : Nat) (State : Type) [DecidableEq State] where
  classify : Row w → Row w → State
  dead : State
  terminal : State → Nat
  next : State → List State
  dead_end : terminal dead = 0
  dead_next : next dead = []
  valid : ∀ a b, ((if legal a b (blank w) then 1 else 0) = terminal (classify a b)) ∧
    (((rows w).filter (legal a b)).map (classify b)).filter (· != dead) = next (classify a b)

namespace Boundary
variable {w : Nat} {State : Type} [DecidableEq State] (B : Boundary w State)

def walk : Nat → State → Nat
  | 0, s => B.terminal s
  | n+1, s => sumAt (B.next s) (walk n)

theorem dead_zero (n : Nat) : B.walk n B.dead = 0 := by
  cases n <;> simp [walk,B.dead_end,B.dead_next,sumAt]

theorem computes (n : Nat) (a b : Row w) :
    (boards w n).countP (legalFrom a b) = B.walk n (B.classify a b) := by
  induction n generalizing a b with
  | zero =>
    have hb := (B.valid a b).1
    cases hh : legal a b (blank w) <;> simpa [boards,legalFrom,walk,hh,List.countP_cons] using hb
  | succ n ih =>
    rw [boards,countBlocks,walk,←(B.valid a b).2,filter_sum,sumAt_map,filter_sum]
    apply congrArg (sumAt (rows w))
    funext c
    cases hp : legal a b c with
    | false => simp [List.countP_map,Function.comp_def,legalFrom,hp]
    | true =>
      by_cases hd : B.classify b c = B.dead
      · simpa [sumAt,List.countP_map,Function.comp_def,legalFrom,hp,hd,B.dead_zero] using ih b c
      · simpa [sumAt,List.countP_map,Function.comp_def,legalFrom,hp,hd] using ih b c

theorem count_eq (n : Nat) : count w n = B.walk n (B.classify (blank w) (blank w)) :=
  B.computes n _ _
end Boundary
end Strip
