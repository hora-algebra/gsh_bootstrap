module

public import GSH.Mixed.Geom.MixedEnds

@[expose] public section

/-!
Equations (12.5) on the actual ordered projection. The estimates
feed the U-slot introduction and the later recovery at a V.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

namespace Group
variable {B Q : Group α} {a b : Nat} {y : Run α → Prior → D}

theorem Sender.contact (send : Sender K w B) (out : Outgoing K w b)
    (route : ToHigh K w B b) (e : t=K.project w T y) :
    ∃ U : Panel K w T t, ∃ i : Nat, ∃ l m r,
      U.At y l (m++r) ∧ U.run=B.run ∧
      Join K w (l++[B.run]) m r (B.last R) b ∧
      U.fromLeft B.y=(i:Int) ∧ i+K.loss w .first ((l++[B.run])++m)=b ∧
      U.start+90*g.base≤i ∧ i≤U.stop+3*g.d := by
  obtain ⟨l,m,r,h⟩ := send.high out route
  have pos : K.runs w=l++B.run::(m++r) := by
    rw [h.order];simp [List.append_assoc]
  obtain ⟨U,p,eq⟩ := Panel.at_list e pos
  have long := send.long eq
  have x := h.sender p send.good eq rfl
  rw [h.displacement,←eq] at x
  change U.fromLeft B.y=Join.contact K w ((l++[U.run])++m) b at x
  rw [eq] at x
  unfold Join.contact at x
  refine ⟨U,(U.fromLeft B.y).toNat,l,m,r,p,eq,h,?_⟩
  omega

theorem Receiver.contact (recv : Receiver K w Q) (inc : Incoming K w a)
    (route : ToLow K w a Q) (e : t=K.project w T y) :
    ∃ Z : Panel K w T t, ∃ i : Nat, ∃ l m r,
      Z.At y (l++m) r ∧ Z.run=Q.run ∧
      Join K w l m (Q.run::r) a (Q.first R) ∧
      Z.fromRight Q.x=(i:Int) ∧ i+K.loss w .first l=a ∧
      Z.start≤i ∧ i+90*g.base≤Z.stop := by
  obtain ⟨l,m,r,h,enter⟩ := recv.high inc route
  obtain ⟨Z,p,eq⟩ := Panel.at_list e h.order
  have long := recv.long eq (by rw [p.fromPrior];exact enter)
  have x := h.receiver p eq rfl
  rw [←eq] at x
  change Z.fromRight Q.x=Join.contact K w l a at x
  unfold Join.contact at x
  refine ⟨Z,(Z.fromRight Q.x).toNat,l,m,r,p,eq,h,?_⟩
  omega

end Group
end
end GSH.Mixed.Geom
