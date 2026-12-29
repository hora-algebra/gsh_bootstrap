module

public import GSH.Scaled.Records
public import GSH.Scaled.Bridge

@[expose] public section

/-!
The abstract dispatch supplies all module dimensions. The
remaining choices attach finite relations to the constructed
tags. This separation permits a guard to depend on the inner
part and a supplementary phase to depend on its certificate.
-/
set_option autoImplicit false
namespace GSH.Scaled
open Stages Coarse Multiple FineSignal Physical
variable {σ τ r δ : Int} {m d n k f c : Nat} {L H A E I : Type}
    {U : Demand (n+4)} {S : Seed σ}
    {G : Clock S A E k U δ f c} {Y : Scale L H m r}

structure Wiring (G : Clock S A E k U δ f c) (Y : Scale L H m r)
    (I : Type) (d : Nat) (τ : Int) where
  guard : G.T → Guard (S.order G.part)
  mode : G.T → Bool
  plan : Alphabet (Primary n E) f → Y.Plan d
  project : E → I
  fine : L → Info n I
  offset : G.T → Int
  tp : 0<τ
  exponent : τ∣σ
  mult : Y.stride d=S.D
  dp : 0<d
  tol : 100≤r
  room : r+5≤narrow δ

namespace Wiring
variable (W : Wiring G Y I d τ)

noncomputable def P : Coupling G Y d where
  A := G.place W.guard
  plan := W.plan
  extension := W.mode
  pos := W.dp
  room := W.room

noncomputable def answer : Reading W.P (Info n I) where
  main := fun l => (role l.1 l.2.1.1,W.project l.2.1.2)
  fine := W.fine
  tol := W.tol

theorem role_eq (t : G.T) : (W.answer.info t).1=role t.1 (G.hint t) := rfl

theorem stride : W.P.D=G.B.R.D := W.mult
theorem order : W.P.N=G.B.R.a.total (n+3) := by
  rw [Coupling.N,W.stride]
  exact G.B.high_eq

noncomputable def C : Bridge W.P A I n τ k where
  B := W.answer
  F := G.B.R.frame n W.tp W.exponent
  total := W.order.symm
  cert := G.cert
  offset := W.offset
  divides := by
    intro t j eq i le _
    rw [W.stride]
    have bd := ordinary_bound (show role t.1 (G.hint t)=.ordinary j from eq)
    exact G.B.cap_div t.1 (j:=i+1) (by omega)

noncomputable def frame := W.C.frame

theorem frame_total : W.frame.N=G.B.R.a.total (n+3) := rfl

variable {W} {x y : W.P.Arm}

theorem physical (l : W.P.left x) :
    ∃ v, Signed (G.B.R.width (index x.t.1)) v ∧
      W.P.physical x=G.B.R.cut (index x.t.1) (G.hint x.t).val v x.g x.α := by
  obtain ⟨_,u,a,b⟩ := l.1
  refine ⟨Ordinary.val u x.t.1,G.B.signed a,?_⟩
  rw [Coupling.physical,←b,W.stride]
  rfl

theorem guarded (l : W.P.left x) : Signed G.B.R.Q x.g :=
  (W.guard x.t).bound l.1.1

theorem alpha (l : W.P.left x) : Digit G.B.R.D x.α := W.stride ▸ l.2.1.1

theorem short (l : W.P.left x) : 0<W.P.physical x ∧ 1000*W.P.physical x<W.P.N := by
  obtain ⟨v,z,eq⟩ := physical l
  rw [eq,W.order]
  exact G.B.R.short _ (last _) (by omega) z (guarded l) (alpha l)

theorem long (l : W.P.left x) (out : ∀ j, (W.answer.info x.t).1≠.ordinary j) :
    10000*((W.frame.lev n).M+W.frame.a)<W.P.physical x := by
  obtain ⟨v,z,eq⟩ := physical l
  rw [eq]
  exact G.B.R.later (extras _ (G.hint x.t) out) z (guarded l) (alpha l) _

end Wiring
end GSH.Scaled

