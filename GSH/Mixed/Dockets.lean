module

public import GSH.Mixed.Individual

@[expose] public section

/-!
Realization of a ballot on the represented histories. It is
enough to certify the individual raw offers and whether another
marked record challenges the given raw offer. No oracle for
the first payment is part of this specification.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Archive
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V D P U I K J Q W : Type} {d : Nat}
variable {F : Rules α M D P U I K V d}
variable {B : Desk F Q J} {T : Action α M V}
variable {legal : Geom.Tape α M D d → Prop}
variable {G : Archive B T legal}
variable {S : Ballot (Geom.Symbol α M D d) Q J V W}

/-- At one marked arrival. The extra split marks the proposed
start, with W distinguishing coincident and installed slots. -/
structure Accurate (B : Desk F Q J) (T : Action α M V)
    (S : Ballot (Geom.Symbol α M D d) Q J V W)
    (m : Seat α M D P U K d) (q : Q) (x y : Geom.Tape α M D d) : Prop where
  fields : S.fields q x y=B.fields m x.length
  fallback : S.idle q x y=(if y=[] then (F.page m.state).closing else T.zero)
  offered : ∀ i v, B.Request m x.length i v →
    ∃ w l t, x=l++t ∧ S.offer q w (B.action m i v) l t y ∧
      (S.rejected q w l t y ↔ ∃ j, (F.board m.state).E.Challenge i j)
  resolved : ∀ w e l t, x=l++t → S.offer q w e l t y →
    ∃ i v, B.Request m x.length i v ∧ B.action m i v=e ∧
      (S.rejected q w l t y ↔ ∃ j, (F.board m.state).E.Challenge i j)

variable {m : Seat α M D P U K d} {q : Q} {x y : Geom.Tape α M D d}
namespace Accurate
variable (h : Accurate B T S m q x y)
include h

theorem agreement (e : Remedy Q V) :
    S.present q x y e ↔
      ∃ i v, B.focus m x.length=some (i,v) ∧ B.action m i v=e := by
  constructor
  · rintro ⟨w,l,t,b,p,no⟩
    obtain ⟨i,v,individual,eq,signed⟩ := h.resolved _ _ _ _ b p
    exact ⟨i,v,(B.decision _ _ _ _).mpr ⟨individual,fun z => no (signed.mpr z)⟩,eq⟩
  · rintro ⟨i,v,made,rfl⟩
    obtain ⟨ready,n⟩ := (B.decision _ _ _ _).mp made
    obtain ⟨w,l,t,b,issued,g⟩ := h.offered _ _ ready
    exact ⟨w,l,t,b,issued,fun z => n (g.mp z)⟩

theorem same : (S.round B.init).step q x y=B.site T m x.length (decide (y=[])) := by
  unfold Desk.site
  cases win : B.focus m x.length with
  | none =>
    have no : ¬∃ e, S.present q x y e := by
      rintro ⟨e,p⟩
      obtain ⟨_,_,b,_⟩ := (h.agreement _).mp p
      rw [win] at b
      contradiction
    simp only [Ballot.round,Ballot.choose,dite_eq_right no,h.fields,h.fallback]
    simp [Desk.event]
  | some z =>
    obtain ⟨i,v⟩ := z
    have ok : ∃ e, S.present q x y e :=
      ⟨_,(h.agreement _).mpr ⟨i,v,win,rfl⟩⟩
    have eq : B.action m i v=ok.choose := by
      obtain ⟨j,u,b,e⟩ := (h.agreement _).mp ok.choose_spec
      rw [win] at b
      cases b
      exact e
    simp only [Ballot.round,Ballot.choose,dite_eq_left ok,←eq,h.fields]
    rfl

end Accurate

def Dockets (G : Archive B T legal) (S : Ballot (Geom.Symbol α M D d) Q J V W) :=
  ∀ ⦃m p q⦄, G.rep m p q →
    ∀ x y, m.state.front.bare=x++y → x≠[] → Accurate B T S m q x y

theorem Dockets.reports (h : G.Dockets S) : G.Proof (S.round B.init) :=
  fun _ _ _ rep _ _ e n => (h rep _ _ e n).same

theorem Dockets.regular (h : G.Dockets S) (shared : G.Shared)
    (q : Listed Q) (i : Listed J) (v : Listed V) (w : Listed W)
    (valid : Observable legal) (checks : S.Regular) :
    ((S.round B.init).query legal).Tests :=
  tests shared h.reports rfl q i v valid (checks.steps q v w B.init)

end
end GSH.Mixed.Hot.Archive
