module

public import GSH.Necklaces.Deployment

@[expose] public section

/-!
The unshifted reservation required by Dispatch.Station. Each
right only tests the possible shifts independently of its
opposite, even though the intended rate of losses is charged
to concrete copies of the combined preliminary request.
-/
set_option autoImplicit false
namespace GSH.Necklaces
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch GuardBook GuardScale
variable {A M V P R I J H E : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {h : Nat} {B : Before K D J h}

variable {G : Pinning.Config E K.n K.τ}
  {f g : High.Line A} {q v x y z Q d u : Int}
  {W : Schema (Name Q A) (Stamp Q) R}
namespace Unshifted
variable (S : Station K G) (C : Binding G W) (l : Short Q q g)
  {Δ : Int → Prop} {role : Physical.Role K.n} {j : G.J}
  {b : G.B} {t : S.tag}


def ready (l : Short Q q g) (x z : Int) (Δ : Int → Prop)
    (pre : G.J → Prop) (t : S.tag) (u u' : Int) : Prop :=
  u=u' ∧ pre (S.B.proj t.1) ∧
    C.survives S.B (z:=z) Δ l.typeOf (l.phase (x+u)) t u

variable {S}
theorem true_phase {i : Fin G.copies} {D : S.B.Draft z role j b ((v-x)/G.D)}
    {r : Pinning.Assembly.Request D}
    (cutoff : Q≤G.Q₀)
    (extra : role=.inner ∨ role=.outer)
    (p : r.Issued i t u y)
    (tag : S.B.Aphase t.1=(v-x)%G.D) :
    l.phase (x+u)=l.phase v := by
  have pos := l.least.1
  have small := Int.le_trans l.small cutoff
  have non : ∀ f, (S.F.info t).1≠.ordinary f := by
    have v : (S.F.info t).1=role := congrArg Prod.fst p.1.1
    intro f
    rw [v]
    rcases extra with rfl|rfl <;> simp
  have e := S.B.extra_phase p.1.2.2.1 non tag p.2.2.2.2.2.2.2.1
  have h := Mix.Residues.down e (Int.dvd_trans (Int.dvd_mul_right q K.τ)
      (G.phases _ pos small))
  refine l.congr ?_
  rw [Int.add_emod,h,←Int.add_emod,show x+(v-x)=v by omega]

theorem station (S : Station K G) (cutoff : Q≤G.Q₀)
    (extra : role=.inner ∨ role=.outer)
    (few : Mix.Small Δ 2)
    (rich : ∀ i, ∃ b, C.params b=i)
    {pre : G.J → Prop} (ok : pre j) (v x z : Int) :
    ∃ b, S.survives j b v x z role (ready S C l x z Δ pre) 82 := by
  obtain ⟨ρ⟩ := C.reserve S.B z few l.typeOf (l.phase v)
  obtain ⟨b,h⟩ := rich (ρ.inputs false)
  refine ⟨b,?_⟩
  intro draft req
  refine ⟨ρ.lost,ρ.few,?_⟩
  intro i u t w y live step _
  refine ⟨rfl,?_,?_⟩
  · have name : S.B.proj t.1=j :=
      (congrArg G.before (congrArg Prod.snd live.1.1)).trans req.early
    rwa [name]
  · rw [true_phase l cutoff extra live step]
    exact ρ.holds extra live h u

end Unshifted
end
end GSH.Necklaces

