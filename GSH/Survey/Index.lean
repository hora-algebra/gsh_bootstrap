module

public import GSH.Survey.Report

@[expose] public section

/-! Register the first departure at each candidate period. -/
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
variable {X : Type} {m : Int} {cap : Nat}
namespace Reading
variable (J : Reading F X) (n cap : Nat) (m : Int)

def item (b q : Nat) (t : Tape A M Y g.d) (i r : Nat) : Report A M X where
  width := min cap (r-i)
  residue := ((r-i:Nat):Int)%m
  suffix := allowed F n t r
  literal := rawWindow (T:=T) (R:=R) n t r
  entry := J.value b q t i r

def report (b q : Nat) (t : Tape A M Y g.d) (i : Nat) :=
  if a : ∃ r, Departure T R t i b q r then some (J.item n cap m b q t i a.choose)
  else none

def input (t : Tape A M Y g.d) (i : Nat) : Input A M X s g where
  initial := pocket F n t i
  all := fun b q => J.report n cap m b.val (q.val+1) t i

theorem found (v : Departure T R t i b q r) :
    J.report n cap m b q t i = some (J.item n cap m b q t i r) := by
  have a : ∃ r, Departure T R t i b q r := ⟨_,v⟩
  rw [report,dite_eq_left a,←v.unique a.choose_spec]

theorem read {y : Report A M X} :
    J.report n cap m b q t i=some y ↔
    ∃ r, Departure T R t i b q r ∧ J.item n cap m b q t i r=y := by
  constructor
  · unfold report
    split
    next h => exact fun x => ⟨_,h.choose_spec,Option.some.inj x⟩
    simp
  rintro ⟨r,v,rfl⟩
  exact J.found n cap m v

theorem item_arc (pos : 0<m) (b q : Nat) : Arc (J.item n cap m b q) :=
  ((((Arc.cap cap).two (residue pos) Report.mk).two (allowed_marked F n).right
    (fun f x => f x)).two (raw_marked (F:=F) n).right (fun f x => f x)).two (J.regular b q)
      (fun f x => f x)

theorem finite (pos : 0<m) (b q : Nat) : Marked (J.report n cap m b q) := by
  apply Marked.dynamic (arc F b q) (J.item_arc n cap m pos b q)
  intro t i y _
  rw [read]
  constructor
  · rintro ⟨r,v,e⟩
    exact ⟨_,by have := v.size;omega,v.last,v,e⟩
  rintro ⟨r,_,_,v,e⟩
  exact ⟨_,v,e⟩

theorem regular_input (pos : 0<m) : Marked (J.input n cap m) :=
  (pocket_marked F n).two
    (Marked.families (Listed.fin _) (fun b =>
      Marked.families (Listed.fin _) (fun q => J.finite n cap m pos b.val (q.val+1))))
    Input.mk

end Reading
end
end GSH.Survey
