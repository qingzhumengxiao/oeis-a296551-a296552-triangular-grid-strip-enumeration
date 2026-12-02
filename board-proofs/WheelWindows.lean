import BoardPaths

namespace Strip.Wheels
open Strip

abbrev Site := Int × Int
def around : List Site := [(0,0),(0,-1),(0,1),(-1,0),(-1,1),(1,0),(1,-1)]
def plus (p q : Site) : Site := (p.1+q.1,p.2+q.2)

/-- The unique seven-cell wheel covering a black site contains all its occupied neighbours. -/
def wheelAt (black : Site → Bool) (p : Site) : Bool :=
  let sites := around.map (plus p)
  let centers := sites.filter fun c => around.all (fun d => black (plus c d))
  !black p || match centers with
    | [c] => sites.all fun q => !black q || (around.map (plus c)).contains q
    | _ => false

def window {w : Nat} (a b c d e : Row w) : Bool :=
  let rs := [a,b,c,d,e]
  let black := fun (p : Site) =>
    decide (0 ≤ p.1 ∧ p.1 < 5 ∧ 0 ≤ p.2 ∧ p.2 < (w : Int)) &&
      (rs[p.1.toNat]?.getD (blank w)).val.testBit p.2.toNat
  (List.range w).all fun j => wheelAt black (2,(j : Int))

/-- All five-row windows in a sequence satisfy the wheel property on their middle row. -/
def allWindows {w : Nat} : List (Row w) → Prop
  | a::b::c::d::e::rs => window a b c d e = true ∧ allWindows (b::c::d::e::rs)
  | _ => True

def next {w : Nat} (core : List (Row w × Row w)) (a b : Row w) :=
  (rows w).filter fun c => legal a b c && core.contains (b,c)

def verifyWindows {w : Nat} (core : List (Row w × Row w)) : Bool :=
  core.all (fun (a,b) => (next core a b).all (fun c => (next core b c).all
    (fun d => (next core c d).all (fun e => window a b c d e))))

structure Core (w : Nat) where
  fwd : Row w → Row w → Bool
  bwd : Row w → Row w → Bool
  pairs : List (Row w × Row w)
  start : fwd (blank w) (blank w) = true
  stop : bwd (blank w) (blank w) = true
  central : ∀ a b, fwd a b = true → bwd a b = true → (a,b) ∈ pairs
  forward : ∀ a b c, fwd a b = true → legal a b c = true → fwd b c = true
  backward : ∀ a b c, bwd b c = true → legal a b c = true → bwd a b = true
  checked : verifyWindows pairs = true

private theorem oneWindow {w : Nat} (C : Core w) (a b c d e : Row w)
    (h0 : (a,b) ∈ C.pairs) (h1 : (b,c) ∈ C.pairs) (h2 : (c,d) ∈ C.pairs)
    (h3 : (d,e) ∈ C.pairs) (x : legal a b c = true) (y : legal b c d = true)
    (z : legal c d e = true) : window a b c d e = true := by
  have mem (u v t : Row w) (h : (v,t) ∈ C.pairs) (l : legal u v t = true) :
      t ∈ next C.pairs u v := by simp [next,rows,l,h]
  have h := List.all_eq_true.mp C.checked (a,b) h0
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h c (mem _ _ _ h1 x))
    d (mem _ _ _ h2 y)) e (mem _ _ _ h3 z)

/-- Extend by two zero rows; the second zero row is always legal. -/
private theorem padLegal {w} (a b : Row w) (xs : List (Row w)) :
    legalFrom a b xs = true → legalFrom a b (xs ++ [blank w,blank w]) = true := by
  induction xs generalizing a b with
  | nil =>
    intro h
    have z (u v : Row w) : legal u (blank w) v = true := by simp [legal,blank,bitsAt]
    simpa [legalFrom,h,z] using h
  | cons x xs ih =>
    simp only [legalFrom,List.cons_append,Bool.and_eq_true]
    exact fun ⟨h,k⟩ => ⟨h,ih _ _ k⟩

private theorem splitLegal {w} {a b c : Row w} {xs : List (Row w)}
    (h : legalFrom a b (c::xs) = true) : legal a b c = true ∧ legalFrom b c xs = true := by
  simpa only [legalFrom,Bool.and_eq_true] using h

private theorem finishesLive {w} (C : Core w) (a b : Row w) (xs : List (Row w))
    (h : legalFrom a b xs = true) : C.bwd a b = true := by
  induction xs generalizing a b with
  | nil =>
    have z : legal b (blank w) (blank w) = true := by simp [legal,blank,bitsAt]
    exact C.backward _ _ _ (C.backward _ _ _ C.stop z) h
  | cons c xs ih =>
    have q := splitLegal h
    exact C.backward _ _ _ (ih _ _ q.2) q.1

private theorem follows {w} (C : Core w) (a b : Row w) (rs : List (Row w))
    (f : C.fwd a b = true) (h : legalFrom a b rs = true) :
    allWindows (a::b::rs) := by
  induction rs generalizing a b with
  | nil => trivial
  | cons c rs ih =>
    have x := splitLegal h
    have fc := C.forward _ _ _ f x.1
    have tail := ih b c fc x.2
    cases rs with
    | nil => trivial
    | cons d rest =>
      cases rest with
      | nil => trivial
      | cons e es =>
        have y := splitLegal x.2
        have z := splitLegal y.2
        have fd := C.forward _ _ _ fc y.1
        have fe := C.forward _ _ _ fd z.1
        exact ⟨oneWindow C _ _ _ _ _ (C.central _ _ f (finishesLive C _ _ _ h))
          (C.central _ _ fc (finishesLive C _ _ _ x.2))
          (C.central _ _ fd (finishesLive C _ _ _ y.2))
          (C.central _ _ fe (finishesLive C _ _ _ z.2)) x.1 y.1 z.1,tail⟩

/-- The two zero rows on each side expose every row of the actual board as the middle
row of a five-row window, including the first and final rows. -/
theorem allLegalBoards {w} (C : Core w) (xs : List (Row w))
    (h : legalFrom (blank w) (blank w) xs = true) :
    allWindows (blank w :: blank w :: (xs ++ [blank w,blank w])) :=
  follows C _ _ _ C.start (padLegal _ _ _ h)

end Strip.Wheels
