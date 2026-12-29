module

public import GSH.Survey.Hold

@[expose] public section

/-! Bounded signed data on both sides of a designated point.
The same observation serves the primary and a displaced
provisional reading. -/
set_option autoImplicit false
namespace GSH.Survey
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
variable (F : Almanac T R s C L Y)

structure Pocket (A M : Type) where
  seen : Int → Decorated A M
  bare : Int → Int

def Pocket.zeta (w : Pocket A M) (D a : Int) := corrected D (w.bare a)
def Pocket.line (w : Pocket A M) : High.Line A := fun j => (w.seen j).1

def restrict {X : Type} (n : Nat) (f : Int → X) (x : Int) :=
  if -(n:Int)≤x ∧ x≤n then f x else f 0

theorem restrict_eq {X : Type} {f g : Int → X}
    (same : ∀ x, -(n:Int)≤x → x≤n → f x=g x) : restrict n f=restrict n g := by
  funext x
  unfold restrict
  split
  next h => exact same _ h.1 h.2
  exact same _ (by omega) (by omega)

theorem restrict_marked {X : Type} (n : Nat) {f : Tape A M Y d → Nat → Int → X}
    (a : ∀ x, Marked (fun t i => f t i x)) :
    Marked (fun t i => restrict n (f t i)) := by
  let w (t : Tape A M Y d) (i : Nat) (u : Fin (2*n+1)) := f t i ((u.val:Int)-n)
  have y : Marked w := Marked.families (Listed.fin _) (fun _ => a _)
  apply y.by_equal
  intro t i u j _ _ eq
  apply restrict_eq
  intro x l r
  have := congrFun eq ⟨(x+n).toNat,by omega⟩
  unfold w at this
  simpa only [Int.toNat_of_nonneg (show 0≤x+n by omega),Int.add_sub_cancel] using this

def rawWindow (n : Nat) (t : Tape A M Y g.d) (i : Nat) :=
  restrict n (fun x => Tape.observed T R t (i+x:Int).toNat)

def pocket (n : Nat) (t : Tape A M Y g.d) (i : Nat) : Pocket A M where
  seen := rawWindow (T:=T) (R:=R) n t i
  bare := restrict n (fun x => bare F t (i+x))

include F in
theorem raw_marked (n : Nat) : Marked (rawWindow (Y:=Y) (T:=T) (R:=R) n) := by
  apply restrict_marked (f:=fun t i x => Tape.observed T R t (i+x:Int).toNat)
  intro x
  exact ((Probe.observed T F.ha F.hm R).shift x).current

theorem pocket_marked (n : Nat) : Marked (pocket F n) :=
  (raw_marked (F:=F) n).two (restrict_marked n (f:=fun t i x => bare F t (i+x))
    (fun _ => marked F _)) Pocket.mk

theorem pocket_bare (lo : -(n:Int)≤x) (hi : x≤n) :
    (pocket F n t i).bare x=bare F t (i+x) := by
  simp only [pocket,restrict,ite_eq_left (And.intro lo hi)]

theorem pocket_letter (lo : -(n:Int)≤x) (hi : x≤n) :
    (pocket F n t i).line x=High.line R.letter (letters t) (i+x) := by
  have same (j : Nat) : (Tape.observed T R t j).1=High.line R.letter (letters t) j := by
    have e : (Tape.observed T R t j).1=(Tape.base T R.letter t j).1 := by
      unfold Tape.observed Tape.signal;split <;> rfl
    rw [e,Tape.base,High.line,Int.toNat_natCast,←decorated_letters T t,List.getElem?_map]
    cases (decorated T t)[j]? <;> rfl
  simp only [Pocket.line,pocket,rawWindow,restrict,ite_eq_left (And.intro lo hi)]
  exact (same _).trans (by rw [High.line,High.line,Int.toNat_natCast])

end
end GSH.Survey
