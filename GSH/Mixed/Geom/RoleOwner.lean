module

public import GSH.Mixed.Geom.RoleClock

@[expose] public section

/-! Both raw and owned slots. A late single cannot acquire an
earlier mate after changing the history. A late finished pair
has both records in the common suffix, including a pair crossing
the chosen visit. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {a a' c c' z z' : PortRef α M V D b Aux g.d}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}

open GSH.Dispatch
variable {E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}

namespace Late
variable (h : Late F t u x y)
include h


theorem openPort (old : a.Open L t) (away : x+3*g.d<a.input)
    (new : a'.Known L u) (e : a.Shift a' x y) : a'.Open L u := by
  refine ⟨new,?_⟩
  rintro ⟨z',mate⟩
  have late : y<z'.output := by have := e.input;have := mate.positions;omega
  obtain ⟨z,yes,shift⟩ := h.symm.known mate.1 late
  exact old.2 ⟨z,shift.mate e.symm mate yes old.1⟩

theorem alone (old : a.Alone L t) (away : x+3*g.d<a.input)
    (new : a'.Known L u) (e : a.Shift a' x y) : a'.Alone L u := by
  refine ⟨h.openPort old.1 away new e,?_⟩
  rintro ⟨z',mate⟩
  have late : y<z'.output := by
    have := e.input;have := mate.order F.length_pos;have := new.long;omega
  obtain ⟨z,yes,shift⟩ := h.symm.known mate.2.1 late
  exact old.2 ⟨z,e.symm.mate shift mate old.1.1 yes⟩

theorem across (old : a.Own c L t) (away : x+3*g.d<c.input) :
    ∃ a' c', a'.Own c' L u ∧ a.Shift a' x y ∧ c.Shift c' x y := by
  obtain ⟨c',new,e⟩ := h.known old.end_known (by have := old.end_known.long;omega)
  rcases old with ⟨single,rfl⟩|mate
  · exact ⟨c',c',.inl ⟨h.alone single away new e,rfl⟩,e,e⟩
  obtain ⟨a',k,f⟩ := h.known mate.1 (by have := mate.positions;omega)
  exact ⟨a',c',.inr (f.mate e mate k new),f,e⟩

theorem own (old : a.Own c L t)
    (far : (F.line t).clock s.δ x+800*s.δ≤(F.line t).clock s.δ c.output) :
    ∃ a' c', a'.Own c' L u ∧ a.Shift a' x y ∧ c.Shift c' x y := by
  have := h.paid old.end_known (by omega)
  have := F.space.facts;have := F.space.large
  exact h.across old (by omega)

theorem own_site (old : a.Own c L t) (site : (F.line t).site q) (early : q≤c.output)
    (far : x+800*s.δ≤q) :
    ∃ a' c', a'.Own c' L u ∧ a.Shift a' x y ∧ c.Shift c' x y := by
  have := h.approach old.end_known site early
  have := F.space.facts;have := F.space.large
  exact h.across old (by omega)

theorem own_price (old : a.Own c L t) :
    (F.line t).clock s.δ c.output≤(F.line t).clock s.δ a.output+141*s.δ := by
  rcases old with ⟨_,rfl⟩|mate
  · omega
  have := mate.2.1.span h.old F
  have := (F.line t).at_most s.δ mate.positions.1
  have := mate.positions
  have := F.space.facts;have := F.space.large
  omega

theorem own_far (old : a.Own c L t)
    (far : (F.line t).clock s.δ x+800*s.δ≤(F.line t).clock s.δ c.output) :
    (F.line t).clock s.δ x+400*s.δ≤(F.line t).clock s.δ a.output := by
  have := h.own_price old;omega

theorem agree (old : a.Own c L t) (away : x+3*g.d<c.input)
    (new : a'.Known L u) (new' : c'.Known L u)
    (e : a.output+y=a'.output+x) (f : c.output+y=c'.output+x) :
    a'.Own c' L u := by
  obtain ⟨d,d',both,p,q⟩ := h.across old away
  have := p.output;have := q.output
  rw [←both.start.1.same new F.length_pos (by omega),←both.end_known.same new' F.length_pos
    (by omega)]
  exact both

end Late
end
end GSH.Mixed.Cold
