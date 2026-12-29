module

public import GSH.Mixed.HHDecode

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}

variable {x' y' : Incidence.Program α M V D₀ b Aux g.d}
    {z₁ z₂ : V} {Θ : Nat} {k' a₀ c₀ : Nat}

variable {k₀ k₁ x₀ x₁ c₁ h₀ h₁ i₀ i₁ j₀ j₁ index₀ : Nat}
  {role : Control.Role} {u' : Start p M V} {o o' : Ticket p M V}
  {e₀ : EarlierOrder p M V} {z₃ z₄ : V}

variable {P : Line} {m₂ m₃ : Nat} {z₀' : Mandate p M V}
    {C₀ C₁ : Pay.Tape (Content p M V)}
    {y₀ y₁ : Content p M V}


theorem elapsed_at (seat : Attend P q) (base : i≤q) (le : q≤j) :
    elapsed P i j=elapsed P i q+elapsed P q j := by
  have a : block P i≤block P q := P.label_mono base
  have b : block P q≤block P j := P.label_mono le
  unfold elapsed
  rw [ite_eq_left seat]
  omega

theorem AtAge.redirect (seat : Attend P q) (lt : q<j)
    (large : elapsed P q j≤m) :
    AtAge P i j m ↔ AtAge P i q (m-elapsed P q j) := by
  have pos := elapsed_pos (P:=P) lt
  constructor
  · intro aged
    rcases aged with ⟨_,_⟩|⟨before,yes,exactly⟩
    · omega
    rcases Nat.lt_trichotomy i q with low|same|high
    · exact .inr ⟨low,yes,by
        rw [←exactly,elapsed_at seat (Nat.le_of_lt low) (Nat.le_of_lt lt)]
        omega⟩
    · subst i
      exact .inl ⟨rfl,by omega⟩
    have := strict high yes (Nat.le_of_lt before)
    omega
  rintro (⟨rfl,left⟩|⟨low,yes,eq⟩)
  · exact .inr ⟨lt,seat,by omega⟩
  exact .inr ⟨by omega,yes,by
    rw [elapsed_at seat (Nat.le_of_lt low) (Nat.le_of_lt lt),eq]
    omega⟩

theorem Almanac.redirect (ok : permitted L w) (seat : Attend (F.changed w) q) (lt : q<j)
    (large : elapsed (F.changed w) q j≤m) (size : m<p.L.d) :
    F.newer w j m=F.newer w q (m-elapsed (F.changed w) q j) := by
  by_cases b : ∃ i, AtAge (F.changed w) i q (m-elapsed (F.changed w) q j)
  · obtain ⟨i,earlier⟩ := b
    have le : i≤q := by rcases earlier with z|z <;> omega
    rw [newer_visit ok le earlier (by omega),newer_visit ok (Nat.le_trans le (Nat.le_of_lt lt))
      ((AtAge.redirect seat lt large).mpr earlier) size]
  cases k : F.newer w j m with
  | some z =>
    obtain ⟨i,_,_,_,_,age,_⟩ := witnessed k
    exact False.elim (b ⟨_,(AtAge.redirect seat lt large).mp age⟩)
  | none =>
    cases z : F.newer w q (m-elapsed (F.changed w) q j) with
    | none => rfl
    | some t =>
      obtain ⟨i,_,_,_,_,age,_⟩ := witnessed z
      exact False.elim (b ⟨_,age⟩)

end
end GSH.Mixed.Cold
