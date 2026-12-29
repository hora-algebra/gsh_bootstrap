module

public import GSH.Mixed.Geom.West

@[expose] public section

/-! All contenders lie in a common two-delay collar. This
already forces the same shift exponent. At exponent zero
spacing identifies the site. At a positive exponent both
private tests agree on the nominal length. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.West
open GSH.Avoider GSH.Dispatch GSH.Pilot GSH.Mix GSH.Mix.Residues
open scoped Classical
noncomputable section

variable {α M V E I : Type} {T : Action α M V}
    {p : PacketSpec.Param} {K : Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {num step u e w z : Int} {reg : Registry I num S.F.N}
    {s : GSH.Sites.Scale} {A : GSH.Recall.Line}
    {d d' c i j : Nat} {l m : S.tag}

theorem unique (ready : Ready S s step) (metric : A.Measured s.δ s.g)
    (a : Names S reg step s A c i l) (b : Names S reg step s A c j m) : i=j ∧ l=m := by
  obtain ⟨u,h,lw,hp,el,hl⟩ := a.2.2.2.1
  obtain ⟨v,k,rw,kp,er,kr⟩ := b.2.2.2.1
  have := a.2.2.1
  have := b.2.2.1
  have := a.close b
  have := b.close a
  have := ready.length lw
  have := ready.length rw
  have := ready.large
  have := metric.order
  have eq : h=k := by
    rcases Int.lt_trichotomy h k with low|same|high
    · have d := Int.mul_le_mul_of_nonneg_right (show h+1≤k from low)
        (Int.le_of_lt ready.pos)
      rw [Int.add_mul,Int.one_mul] at d
      omega
    · exact same
    have d := Int.mul_le_mul_of_nonneg_right (show k+1≤h from high)
      (Int.le_of_lt ready.pos)
    rw [Int.add_mul,Int.one_mul] at d
    omega
  subst k
  have site : i=j := by
    by_cases positive : h≠0
    · obtain ⟨x,xs⟩ := hl positive
      obtain ⟨y,ys⟩ := kr positive
      have := Lift.agree (reg:=reg) xs ys (by omega)
      omega
    rcases Nat.lt_trichotomy i j with xy|same|yx
    · have := metric.spaced i j xy b.2.1 a.1 b.1
      omega
    · exact same
    have := metric.spaced j i yx a.2.1 b.1 a.1
    omega
  have length : u=v := by omega
  subst v
  exact ⟨site,S.B.westUnique lw.1 rw⟩

def claim (S : Station K P) (reg : Registry I num S.F.N) (step : Int)
    (s : GSH.Sites.Scale) (A : GSH.Recall.Line) (c : Nat) : Option (Nat × V) :=
  if h : ∃ j l, Names S reg step s A c j l then
    some (h.choose,(S.read h.choose_spec.choose).1.claim)
  else none

theorem exact (ready : Ready S s step) (metric : A.Measured s.δ s.g)
    (a : Names S reg step s A c i l) :
    claim S reg step s A c=some (i,(S.read l).1.claim) := by
  have h : ∃ j l, Names S reg step s A c j l := ⟨i,l,a⟩
  have := unique ready metric h.choose_spec.choose_spec a
  rw [claim,dite_eq_left h,this.2,this.1]

end
end GSH.Mixed.Geom.West
