module

public import GSH.Scaled.Wiring

@[expose] public section

/-!
Uniform construction of physical offers. Only a late ordinary
offer requires its exact offset as a checked field. Its physical
offset precedes the synthetic P-band position test.
-/
set_option autoImplicit false
namespace GSH.Scaled.Wiring
open Stages Coarse Multiple FineSignal Physical
variable {σ τ r δ : Int} {m d n k f c : Nat} {L H A E I : Type}
    {U : Demand (n+4)} {S : Seed σ}
    {G : Clock S A E k U δ f c} {Y : Scale L H m r}
    {W : Wiring G Y I d τ} {x y : W.P.Arm} {z : Int}

def Positioned (W : Wiring G Y I d τ) (x : W.P.Arm) :=
  ∀ j, role x.t.1 (G.hint x.t)=.ordinary j →
    (j.late=false → W.offset x.t=0) ∧
    (j.late=true → 0≤x.g ∧ W.offset x.t=G.B.R.offset x.g x.α)

theorem band (l : W.P.left x) (u : W.Positioned x)
    {j : High.Family n} (e : (W.answer.info x.t).1=.ordinary j) :
    Band W.C.F j (W.offset x.t) (W.P.physical x) := by
  obtain ⟨v,z,eq⟩ := physical l
  rw [W.role_eq] at e
  obtain ⟨a,b⟩ := u j e
  have oa := G.B.R.offset_le (guarded l) (alpha l)
  have iw := (G.B.R.a.localBounds j.h.val).W
  have ig := (G.B.R.a.localBounds j.h.val).G
  have it := G.B.R.a.initial_lt j.h.val
  have pos := G.B.R.a.initial_pos
  rw [eq]
  cases h : j.late with
  | false =>
    obtain ⟨ee,hh⟩ := early_at e h
    rw [a h,ee,hh]
    rw [ee] at z
    have d := G.B.R.in_A j.h.val z (guarded l) (alpha l)
    refine ⟨fun _ => rfl,Int.le_refl _,?_,?_,?_⟩
    · change 0≤(G.B.R.a.lev (j.h.val+1)).G
      omega
    · unfold High.Frame.band
      simp only [h,Bool.false_eq_true,ite_false,Int.sub_zero]
      exact d
    · change _<(G.B.R.a.lev (j.h.val+1)).W
      omega
  | true =>
    have ee := late_at e h
    rw [ee] at z ⊢
    obtain ⟨gg,rw0⟩ := b h
    rw [rw0]
    refine ⟨fun h' => False.elim (by simp [h] at h'),G.B.R.off_pos gg (alpha l),?_,?_,
      G.B.R.in_P_end _ _ z (guarded l) (alpha l)⟩
    · change _≤(G.B.R.a.lev (j.h.val+1)).G
      have := G.B.R.a.pos 0
      unfold Signed at oa
      unfold Ordinary.Scale.init at *
      omega
    · unfold High.Frame.band
      simp only [h,ite_true]
      exact G.B.R.in_P _ _ z (guarded l) (alpha l)

theorem available (l : W.P.Lhs x) (a : W.answer.valid x.t) (u : W.Positioned x) :
    W.C.live x := by
  have lo := short l.1
  refine ⟨l,a,⟨Int.le_of_lt lo.1,by omega⟩,fun _ e => band l.1 u e,?_⟩
  intro out
  have m := long l.1 out
  have v : 0≤(W.frame.lev n).M := (G.B.R.a.positive n).1
  have o := W.frame.ap
  change (W.frame.lev n).M<W.P.physical x
  omega

theorem offer (g : W.P.Real x y z) (a : W.answer.valid x.t)
    (u : W.Positioned x) :
    W.frame.Offer (tag x) (W.P.physical x) (W.P.physical y) z
      (role x.t.1 (G.hint x.t)) (W.project (G.label x.t.1 x.t.2).1.2) (W.mode x.t) := by
  have live := available g.1 a u
  have eq := g.2.2.1
  exact ⟨rfl,rfl,⟨x,rfl,rfl,live⟩,
    ⟨y,(same.mpr eq).symm,rfl,g.2.1,x,live,eq⟩,g.2.2.2⟩

end GSH.Scaled.Wiring

