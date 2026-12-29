module

public import GSH.Pinning.Assembly

@[expose] public section

/-!
The phase at every passive tag is a literal fixed remainder.
Conversely a surviving left of any family other than an early
ordinary one must be passive by the projection check. A late
displacement above the guard digits is a multiple of the tier
length T.
-/
set_option autoImplicit false
namespace GSH.Pinning.Assembly
open Scaled Physical Stages FineSignal Coarse
variable {E A : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    (B : Assembly P A k)
    {z : Int} {t : B.F.Tag} {x : B.W.P.Arm}

def Aphase (t : B.T) : Int :=
  match (B.recd t).plan with
  | .inr (a,_) => a.val
  | .inl _ => 0

def isLate (t : B.T) := ∀ j, B.typeOf t=.ordinary j → j.late=true

theorem target (t : B.T) : B.W.P.target t=(B.recd t).plan := rfl

theorem passive (v : B.W.answer.valid x.t) (h : B.isLate x.t) :
    ∃ a b, (B.recd x.t).plan=.inr (a,b) := by
  cases e : (B.recd x.t).plan with
  | inr p => exact ⟨p.1,p.2,rfl⟩
  | inl p =>
    obtain ⟨l,i,j⟩ := p
    have f : (.ordinary ⟨l.1.1,false⟩ : Role n)=B.typeOf x.t :=
      congrArg Prod.fst (v l i j e)
    exact Bool.noConfusion (h _ f.symm)

theorem phase (u : B.W.P.left x) (v : B.W.answer.valid x.t) (h : B.isLate x.t) :
    x.α=B.Aphase x.t := by
  obtain ⟨a,b,e⟩ := B.passive (x:=x) v h
  have z := u.2.1
  rw [B.target,e] at z
  rw [Aphase,e]
  exact z.2.2

theorem offset_range (u : B.W.P.left x) :
    Digit (P.D*B.Q) (x.α+P.D*x.g) := by
  have g : Digit B.Q x.g := (guardLeft (B.lowL u.1.1)).1
  exact Ordinary.combine P.pos u.2.1.1 g

theorem move (u : B.W.P.left x) {j : Nat} (e : index x.t.1=j+1) :
    (B.F.lev (j+1)).T∣B.W.P.physical x-(x.α+P.D*x.g) := by
  obtain ⟨v,d,m⟩ := Wiring.physical u
  rw [e] at d m
  rw [m]
  exact (B.G.B.R.in_P j (B.G.hint x.t).val d (Wiring.guarded u) (Wiring.alpha u)).2.2

theorem before (u : B.W.P.left x) {j : Nat} (lt : j<index x.t.1) :
    B.W.P.physical x%(B.F.lev j).L=(x.α+P.D*x.g)%(B.F.lev j).L := by
  cases e : index x.t.1 with
  | zero => omega
  | succ a =>
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    exact Int.dvd_trans (B.G.B.R.a.before (show j≤a by omega)) (B.move u e)

theorem small (u : B.W.P.left x) :
    B.W.P.physical x%P.Φ=(x.α+P.D*B.pre x.t)%P.Φ := by
  have div : P.Φ∣B.Q := Int.dvd_trans (Int.dvd_mul_right ..) (Int.dvd_mul_right ..)
  obtain ⟨q,_,z⟩ := guardLeft (B.lowL u.1.1)
  have guardEq : x.g%P.Φ=B.pre x.t%P.Φ := (guardLeft (B.lowL u.1.1)).2.1
  obtain ⟨_,w,_,eq⟩ := u.1
  have hi : x.a%P.Φ=B.pre x.t%P.Φ := by
    rw [←eq,Int.add_emod,
      Int.emod_eq_zero_of_dvd (Int.dvd_trans div (B.W.P.A.root _ _)),
      Int.zero_add,Int.emod_emod]
    exact guardEq
  change (x.α+P.D*x.a)%P.Φ=_
  rw [Int.add_emod,Int.add_emod x.α (P.D*B.pre x.t),Int.mul_emod,
    Int.mul_emod P.D (B.pre x.t),hi]

theorem nonOrd {t : B.T} (h : ∀ j, B.typeOf t≠.ordinary j) : B.isLate t :=
  fun j hj => (h j hj).elim

theorem extra_before (l : B.F.L t z) (h : ∀ j, (B.F.info t).1≠.ordinary j) :
    ∃ g, (B.guard t.1).L g ∧
      Digit (P.D*B.Q) (B.Aphase t.1+P.D*g) ∧
      z%(B.F.lev n).L=(B.Aphase t.1+P.D*g)%(B.F.lev n).L ∧
      z%P.Φ=(B.Aphase t.1+P.D*B.pre t.1)%P.Φ := by
  obtain ⟨w,rfl,rfl,hw⟩ := l
  have ph := B.phase hw.1.1 hw.2.1 (B.nonOrd h)
  change ∃ g, (B.guard w.t).L g ∧
      Digit (P.D*B.Q) (B.Aphase w.t+P.D*g) ∧
      B.W.P.physical w%(B.F.lev n).L=(B.Aphase w.t+P.D*g)%(B.F.lev n).L ∧
      B.W.P.physical w%P.Φ=(B.Aphase w.t+P.D*B.pre w.t)%P.Φ
  rw [←ph]
  exact ⟨w.g,hw.1.1.1.1,B.offset_range hw.1.1,B.before hw.1.1
    (extras w.t.1 (B.G.hint w.t) h),B.small hw.1.1⟩

end GSH.Pinning.Assembly

