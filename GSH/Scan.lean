module

public import GSH.Trials

@[expose] public section

/-!
Chapter 4. The elementary observation behind the trial recursions is
that in a band of diameter at most ρ the first marker at or after a
reference takes at most two values. The two answers have a common
representative and complementary bits. This file works in absolute
integer coordinates and includes the cap as a possible answer.
-/
set_option autoImplicit false

namespace GSH.Scan

structure Step where
  raw : Int
  rep : Int
  bit : Bool
  deriving DecidableEq

/-- A marker predicate with its allowed range of references and cap.
Only separation of the markers in the enlarged reference band matters. -/
structure Band where
  mark : Int → Prop
  low : Int
  high : Int
  rad : Int
  cap : Int
  nonempty : low ≤ high
  width : high - low ≤ rad
  room : high + rad < cap
  sep : ∀ a b, low - rad ≤ a → a ≤ high + rad → low - rad ≤ b → b ≤ high + rad →
    mark a → mark b → a=b

namespace Band
variable {B : Band} {x y m t : Int} {s u : Step}

def Ref (B : Band) (x : Int) : Prop := B.low ≤ x ∧ x ≤ B.high

structure First (B : Band) (x m : Int) : Prop where
  lower : x ≤ m
  upper : m ≤ B.cap
  real : m < B.cap → B.mark m
  least : ∀ t, x ≤ t → B.mark t → m ≤ t

theorem First.unique {t : Int} (h : B.First x m) (e : B.First x t) : m=t := by
  have a := h.upper
  have b := e.upper
  rcases Int.lt_trichotomy m t with p|p|p
  · have := e.least m h.lower (h.real (by omega))
    omega
  · exact p
  · have := h.least t e.lower (e.real (by omega))
    omega

theorem first_exists (B : Band) (e : x ≤ B.cap) : ∃ m, B.First x m := by
  suffices h : ∀ d : Nat, B.cap-x ≤ (d : Int) → ∃ m, B.First x m from
    h (B.cap-x).toNat (by omega)
  intro d
  induction d generalizing x with
  | zero =>
    intro t
    exact ⟨B.cap,e,Int.le_refl _,fun h => (Int.lt_irrefl _ h).elim,
      fun _ b _ => by omega⟩
  | succ d ih =>
    intro t
    by_cases a : x=B.cap
    · exact ⟨x,Int.le_refl _,e,by intro l; omega,fun _ b _ => b⟩
    by_cases p : B.mark x
    · exact ⟨x,Int.le_refl _,e,fun _ => p,fun _ b _ => b⟩
    obtain ⟨m,z⟩ := ih (x:=x+1) (by omega) (by omega)
    have := z.lower
    refine ⟨m,by omega,z.upper,z.real,?_⟩
    intro w b l
    have e : x ≠ w := by rintro rfl; contradiction
    exact z.least _ (by omega) l

def Close (B : Band) (x m : Int) : Prop := x-B.rad ≤ m ∧ m ≤ x+B.rad ∧ B.mark m

theorem close_unique (a : B.Ref x) (b : B.Ref y)
    (h : B.Close x m) (g : B.Close y t) : m=t := by
  obtain ⟨v,w⟩ := a
  obtain ⟨vv,ww⟩ := b
  obtain ⟨l,r,p⟩ := h
  obtain ⟨ll,rr,pp⟩ := g
  exact B.sep m t (by omega) (by omega) (by omega) (by omega) p pp

structure Reads (B : Band) (x : Int) (s : Step) : Prop where
  ref : B.Ref x
  first : B.First x s.raw
  near : ∀ t, B.Close x t → s.rep=t ∧ s.bit=decide (t < x)
  far : (∀ t, ¬ B.Close x t) → s.rep=s.raw ∧ s.bit=false

theorem reads_exists (a : B.Ref x) : ∃ s, B.Reads x s := by
  have w := B.width
  have z := B.nonempty
  have c := B.room
  have := a.2
  obtain ⟨m,e⟩ := B.first_exists (x:=x) (by omega)
  by_cases p : ∃ t, B.Close x t
  · obtain ⟨t,r⟩ := p
    refine ⟨⟨m,t,decide (t<x)⟩,a,e,?_,fun f => (f t r).elim⟩
    intro i h
    rw [← close_unique a a r h]
    exact ⟨rfl,rfl⟩
  · exact ⟨⟨m,m,false⟩,a,e,fun t h => (p ⟨t,h⟩).elim,fun _ => ⟨rfl,rfl⟩⟩

theorem Reads.unique (h : B.Reads x s) (g : B.Reads x u) : s=u := by
  have e := h.first.unique g.first
  suffices q : s.rep=u.rep ∧ s.bit=u.bit by
    cases s
    cases u
    simp_all
  by_cases p : ∃ t, B.Close x t
  · obtain ⟨t,r⟩ := p
    exact ⟨(h.near _ r).1.trans (g.near _ r).1.symm,
           (h.near _ r).2.trans (g.near _ r).2.symm⟩
  · have f : ∀ t, ¬B.Close x t := fun t q => p ⟨t,q⟩
    exact ⟨(h.far f).1.trans (e.trans (g.far f).1.symm),
           (h.far f).2.trans (g.far f).2.symm⟩

theorem Reads.cross (h : B.Reads x s) (g : B.Reads y u) (e : s.raw < u.raw) :
    x ≤ s.raw ∧ s.raw < y ∧ B.mark s.raw := by
  have a := h.first.lower
  have b := g.first.upper
  have p := h.first.real (by omega)
  refine ⟨a,?_,p⟩
  apply Classical.byContradiction
  intro q
  have := g.first.least s.raw (by omega) p
  omega

theorem Reads.ordered (h : B.Reads x s) (g : B.Reads y u) (e : s.raw < u.raw) :
    s.rep=s.raw ∧ u.rep=s.raw ∧ s.bit=false ∧ u.bit=true := by
  obtain ⟨a,b,p⟩ := h.cross g e
  obtain ⟨v,w⟩ := h.ref
  obtain ⟨vv,ww⟩ := g.ref
  have z := B.width
  have l := h.near _ ⟨by omega,by omega,p⟩
  have r := g.near _ ⟨by omega,by omega,p⟩
  exact ⟨l.1,r.1,l.2.trans (decide_eq_false (by omega)), r.2.trans (decide_eq_true b)⟩

theorem Reads.diff (h : B.Reads x s) (g : B.Reads y u) (e : s.raw ≠ u.raw) :
    s.rep=u.rep ∧ s.bit ≠ u.bit := by
  rcases Int.lt_trichotomy s.raw u.raw with p|p|p
  · obtain ⟨a,b,c,d⟩ := h.ordered g p
    exact ⟨a.trans b.symm,by simp [c,d]⟩
  · contradiction
  · obtain ⟨a,b,c,d⟩ := g.ordered h p
    exact ⟨b.trans a.symm,by simp [c,d]⟩

/-- Every third raw answer must coincide with one of two different ones. -/
theorem Reads.two {v : Step} (h : B.Reads x s) (g : B.Reads y u)
    (l : B.Reads t v) (e : s.raw ≠ u.raw) : v.raw=s.raw ∨ v.raw=u.raw := by
  by_cases p : v.raw=s.raw
  · exact .inl p
  by_cases q : v.raw=u.raw
  · exact .inr q
  have a := (h.diff g e).2
  have b := (l.diff h p).2
  have c := (l.diff g q).2
  cases ha : s.bit <;> cases hb : u.bit <;> cases hc : v.bit <;> simp_all

end Band
end GSH.Scan
