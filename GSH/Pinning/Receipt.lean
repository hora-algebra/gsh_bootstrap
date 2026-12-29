module

public import GSH.Pinning.Slots

@[expose] public section

/-!
Unilateral recovery of the high tile component and of the
selected digits. The first uses only a quotient and holds
also for the variable inner guard. The second requires the
tag to use a pinned lower block.
-/
set_option autoImplicit false
namespace GSH.Pinning.Assembly
open Scaled Physical Stages FineSignal Coarse
variable {E A : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    (B : Assembly P A k) {t : B.F.Tag} {x x' y : Int}

noncomputable def period := (B.F.lev (n+3)).L
noncomputable def top (z : Int) := B.period*(z/B.period)

theorem period_pos : 0<B.period := B.G.B.R.a.LP _
theorem period_small : 1000*B.period<B.F.N := by
  have p := B.G.B.R.a.total_size (n+3)
  have := (B.G.B.R.a.positive (n+3)).1
  change 1000*(B.G.B.R.a.lev (n+3)).L<B.G.B.R.a.total (n+3)
  omega

theorem estimate (z : Int) : 0≤z-B.top z ∧ 1000*(z-B.top z)<B.F.N := by
  have o := Ordinary.rem B.period_pos z
  rw [top,←Int.emod_def]
  have := B.period_small
  unfold Digit at o
  omega

theorem fixedTop (l : B.F.L t x) (l' : B.F.L t x') (v : B.F.R t y) :
    B.top (x+y)=B.top (x'+y) := by
  obtain ⟨a,rfl,rfl,aa⟩ := l
  obtain ⟨c,e,rfl,cc⟩ := l'
  obtain ⟨b,f,rfl,bb,_⟩ := v
  have div : B.W.P.D*B.W.P.A.W.top a.t.1∣B.period :=
    B.G.B.cap_div _ (last _)
  have eq := fixed_q aa.1.1 cc.1.1 bb.1 (same.mp f.symm)
    (same.mp (e.trans f.symm)) B.period_pos div
  rw [top,top,eq]

theorem fixed_fields (l : B.F.L t x) (l' : B.F.L t x') (v : B.F.R t y)
    (non : (B.F.info t).1≠.inner)
    {keys : List (Pos B.G.part)} (pinned : B.Chosen t.1 keys) :
    ∀ i, (∀ j, i=some j → j∈keys) →
      field B.W.P.A ((x+y)/P.D) i=field B.W.P.A ((x'+y)/P.D) i := by
  obtain ⟨a,rfl,rfl,aa⟩ := l
  obtain ⟨w,e,rfl,ww⟩ := l'
  obtain ⟨b,f,rfl,bb,_⟩ := v
  change B.typeOf a.t≠.inner at non
  have ne : a.t.1≠inner n := fun eq => non ((B.is_inner a.t).mp eq)
  have left : B.W.P.A.L a.t w.g w.a := (same.mp e).1 ▸ ww.1.1.1
  have right : B.W.P.A.R a.t b.g b.a := (same.mp f).1 ▸ bb.1.1
  have eq : w.g=a.g := (B.locked left.1 ne).trans (B.locked aa.1.1.1.1 ne).symm
  intro i inc
  change field _ (_/B.W.P.D) _=field _ (_/B.W.P.D) _
  rw [(Coupling.legal aa.1.1 bb.1 (same.mp f.symm)).2.1,
    (Coupling.legal ww.1.1 bb.1 (same.mp (e.trans f.symm))).2.1]
  cases i with
  | none =>
    rw [eq] at left
    exact fixedResidue aa.1.1.1 left right
  | some i => exact fixedDigit aa.1.1.1 left right (pinned i (inc i rfl))

theorem witnessed (l : B.F.L t x) (l' : B.F.L t x') (v : B.F.R t y)
    (non : (B.F.info t).1≠.inner)
    {keys : List (Pos B.G.part)} (pinned : B.Chosen t.1 keys)
    {p : Int → Prop} (enough : ∀ i, slot B.W.P.A p (some i) → i∈keys) :
    passes B.W.P.A p ((x+y)/P.D)=passes B.W.P.A p ((x'+y)/P.D) := by
  apply equiv
  intro i w
  apply B.fixed_fields l l' v non pinned
  intro j e
  exact enough j (e ▸ w)

end GSH.Pinning.Assembly

