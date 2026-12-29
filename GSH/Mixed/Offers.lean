module

public import GSH.Mixed.Gates

@[expose] public section

/-!
From actual regular marks to all five observations of a finite
agenda. An unavailable or malformed offer never reads the
cache to test any other proposal.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall Hot Hot.Booklet GSH.Control
open PacketSpec (Param)
open Hot.Agenda (key)
open scoped Classical
noncomputable section
variable {A K Y V M D : Type} {p : Param} {d : Nat} {F : FrameTimes} {U : Beacon.Tables p}
  {B : List A → Booklet p K Y V} {w : Bool} {i j : Nat}

variable {α J : Type} {T : Action α M V}
variable (G : Agenda T p D K Y J d)


abbrev Payment (p : Param) (K Y V : Type) := Remedy (Hot.Entry p.L K Y) V

def Decision.canPay (q : Hot.Entry p.L K Y) (e : Payment p K Y V)
    (r : Decision K Y V) :=
  r.valid ∧ Register.Immutable G.target r.order ∧
    ∃ v, r.order.run p.L (G.fresh q)=some v ∧
      (if r.order.command.mode=Pay.Mode.terminalV then none else some (restart p.L v),r.delta)=e

def Decision.receivable (q : Hot.Entry p.L K Y) (e : Payment p K Y V)
    (m : Message p) (b : Prop) (u : Prop)
    (t : Tape α M D d) (j : Nat) : Option (Decision K Y V) → Prop
  | none => False
  | some r => Cleared t j r.order ∧ (r.terminal → u) ∧
    (b → r.terminal=false → m.weak) ∧ r.canPay G q e

theorem accepts (q : Hot.Entry p.L K Y) (e : Payment p K Y V)
    (t : Tape α M D d) (i j : Nat) (b : j≤t.length)
    (len : (G.build q.1 t).size=t.length) :
    let B := G.build q.1 t
    G.own q t i j e ↔ (B.notice i).present ∧ Inspection.Verify B G.times i j ∧
      Decision.receivable G q e (readMsg (B.notice i)) ((B.notice i).isSlot)
        (B.clock (B.size+1)≤B.clock i+G.times.terminal) t j (submitted B i j) := by
  let B := G.build q.1 t
  let P := G.poll q.1 t
  change (P.atPoint G.times G.table i j ∧ _ ∧ _) ↔ _
  rw [atPoint,valid,P.precise]
  have eq : (P.request i).pos=(B.request i).pos := rfl
  have sz : P.size=B.size := len.symm
  change _ ↔ (B.notice i).present ∧ _ ∧ _
  by_cases hit : (B.request i).pos=j
  · have hp := eq.trans hit
    rw [hp,submitted,ite_eq_left hit]
    have l : j≤B.size := len.symm ▸ b
    have hi : (P.notice i).last≤j ↔ (B.notice i).last<j+1 := Nat.lt_succ_iff.symm
    have c : (P.request i).valid ↔ (B.request i).valid ∧ Cleared t j (B.request i).order ∧
      Register.Immutable G.target (B.request i).order := by
      rw [←hit]
      simp only [P,B,Agenda.poll,Page.legal,Page.ends,Booklet.page,Booklet.board,Cleared]
      by_cases terminal : ((G.build q.1 t).request i).order.command.mode=Pay.Mode.terminalV <;>
        simp only [terminal,ite_true,ite_false]
    rw [hi,c,(P.slot (i:=i)),sz]
    constructor
    · rintro ⟨⟨⟨p,⟨v,b,m⟩,l,_,a,o⟩,_⟩,w,k⟩
      exact ⟨p,⟨l,a⟩,b,o,w,v,m,k⟩
    · rintro ⟨p,⟨l',a⟩,b,o,w,v,m,k⟩
      exact ⟨⟨⟨p,⟨v,b,m⟩,l',l,a,o⟩,rfl⟩,w,k⟩
  · rw [eq,submitted,ite_eq_right hit]
    simp only [hit,and_false,Decision.receivable,false_and]

theorem prepare (q : Hot.Entry p.L K Y) (w : Bool) (e : Payment p K Y V)
    (a : Offers (G.build q.1)) :
    Tri (G.offered q w e) := by
  have sig := (a.message w).left
  have give : Span (fun t i j => submitted (G.build q.1 t) (key w i) j) := a.order w
  let ok := fun (z : (Message p × Prop) × Option (Decision K Y V)) t (_ : Nat) j =>
    Decision.receivable G q e z.1.1 z.1.1.isSlot z.1.2 t j z.2
  have k (z : (Message p × Prop) × Option (Decision K Y V)) : Span (ok z) := by
    obtain ⟨⟨m,u⟩,v⟩ := z
    cases v with
    | none => exact (Pos.fixed False).left
    | some r =>
      exact (cleared r.order).right.map (fun b => b ∧ (r.terminal → u) ∧
        (m.isSlot → r.terminal=false → m.weak) ∧ r.canPay G q e)
  have d := ((sig.two (a.room G.times w) Prod.mk).two give Prod.mk).bind (g:=ok) k
  have z := (sig.map Message.present).two ((a.verify G.times w).two d And) And
  have z' : Span (fun t i j => G.own q t (key w i) j e) :=
    z.iff (fun t i j _ l => (accepts G q e t _ _ l (a.length t)).symm)
  exact z'.raw

theorem idle_value (q : Hot.Entry p.L K Y)
    (a : Offers (G.build q.1)) : Bilateral (G.idle q) := by
  have v := zero_seal.two a.charge (fun clear x => if clear then T.zero else x)
  apply ((Bilateral.right Observable.empty_word).branch
    (Bilateral.joined v) (Bilateral.left (Observable.fixed T.zero))).by_equal
  intro x y t u e
  by_cases a : seals (x++y)=0 <;> by_cases b : seals (t++u)=0 <;>
    simpa only [Agenda.idle,Agenda.poll,a,b,ite_true,ite_false] using e

theorem observableAgenda
    (queries : ∀ q, Bilateral (G.query q))
    (a : ∀ y, Offers (G.build y)) : G.Finite := by
  have h (y : Y) : Inspection (G.poll y) :=
    ⟨fun _ => rfl,(a y).zero,(a y).old,(a y).active,(a y).finish,(a y).gap⟩
  have g (y : Y) : Designated (G.poll y) :=
    ⟨(a y).within,(a y).graph,(a y).flags⟩
  exact ⟨queries,fun q => idle_value G q (a q.1),fun q w e => prepare G q w e (a q.1),
    fun q w => previous G q w (h _) (g _),fun q w => subsequent G q w (h _) (g _)⟩

end
end GSH.Mixed.Cold
