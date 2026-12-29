module

public import GSH.Mixed.Geom.OriginPair
public import GSH.Mixed.Geom.Ownership

@[expose] public section

/-! Crossings for the compiler's own mate predicate, without
requiring either projected opposite age to be exact globally. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Incidence Cold
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {T : Action α M V}
    {p : PacketSpec.Param} {E : Beacon.Tables p} {n : Nat} {D : Beacon.Ports E n}
    {L b : Nat} {g : RawScale} {R : Raw α g} {K : Control R} {P : Pins K} {w : Word α}
    {t : Tape α M (Record D M V b Aux) g.d}
    {y : Run α → Prior → Record D M V b Aux}
    {U Z : Panel K w T t} {B Q : Group α} {a c n₁ n₂ h x : Nat}
    {u v : PortRef α M V D b Aux g.d}

namespace Panel

theorem Matched.adjoin (met : U.Matched Z) (left : U.Actual y) (right : Z.Actual y)
    (order : U.stop≤Z.start) : Adjoining U Z y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := (matched_iff order).mp met
  refine ⟨left,right,met.sides.1,met.sides.2,order,?_⟩
  unfold nominalStop nominalStart
  omega

theorem at_mate (text : t=K.project w T y) (small : L≤80*g.base) (pos : 0<L)
    (met : u.Mate v L t) :
    ∃ U Z : Panel K w T t, Adjoining U Z y ∧ U.ref=u ∧ Z.ref=v := by
  obtain ⟨U,left,_,rfl⟩ := at_ref text small pos met.1
  obtain ⟨Z,right,_,rfl⟩ := at_ref text small pos met.2.1
  obtain ⟨before,q⟩ := (mate_iff met.1 met.2.1).mp met
  exact ⟨U,Z,q.adjoin left right before,rfl,rfl⟩

end Panel

variable {s : GSH.Sites.Scale} {C : Code α M}
    {A : Timeline T R s C L (Record D M V b Aux)} {j : Nat}

theorem HighOrigin.record_split (h : HighOrigin P w y A n₁ a c n₂ j)
    (met : u.Mate v L A.text)
    (earlier : u.output-100*s.δ<j) (later : j<v.output-100*s.δ) :
    ∃ U Z : Panel K w T A.text, Adjoining U Z y ∧ U.ref=u ∧ Z.ref=v ∧
      U.run.hi<a ∧ Crossing P Z a c := by
  have pos : 0<L := by have := A.space.facts;omega
  obtain ⟨U,Z,pair,rfl,rfl⟩ := Panel.at_mate h.text h.fit pos met
  exact ⟨U,Z,pair,rfl,rfl,h.split pair earlier later⟩

end
end GSH.Mixed.Geom
