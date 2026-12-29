module

public import GSH.Mixed.HHStored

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

variable {k₀ k₁ x₀ x₁ c₁ h₀ h₁ i₀ i₁ j₀ j₁ index : Nat}
  {role : Control.Role} {u' : Start p M V} {o o' : Ticket p M V}
  {e₀ : EarlierOrder p M V} {z₃ z₄ : V}


theorem Queue.trial.read (b : Frontier E w q)
    (u₀ : Queue.trial J E w x₀ q i k u (EchoTable.after F w q) e₀ o) :
    ∃ c₀, StoredClaim J E w q x₀ u e₀ i c₀ k o := by
  obtain ⟨past,early,before,seat,clear,⟨⟨time,role,source,allow,pass,m,sign⟩,use⟩|
    ⟨⟨old,source,same,sign⟩,rfl,rfl,d⟩⟩ := u₀
  · have knd : e₀.role≠.old := fun e => Dossier.kind_fresh _ (role.trans e)
    have span : i≤E.closeAt w i := by
      by_cases slot : (E.announce w i).isSlot
      · exact (E.owns slot).2.order.1
      rw [E.plain slot];exact Nat.le_refl _
    have f : (E.announce w i).isSlot →
        E.closeAt w i<q ∧ E.pilot.Qualified E.radius w i := by
      intro s
      obtain ⟨a,c,rfl,e⟩ := pass s
      have d := (E.low_at b.ok e.1).2
      exact ⟨d.symm ▸ e.order,(EchoTable.Early.actual b time e.1).mpr e⟩
    have lt : E.closeAt w i<q := by
      by_cases slot : (E.announce w i).isSlot
      · exact (f slot).1
      rwa [E.plain slot]
    refine ⟨_,past,early,.inr ⟨role,rfl,allow,use⟩,span,.inl lt,before,?_,m,seat,
      fun x => (f ((Dossier.slot_kind _).mp (role.trans x))).2,?_,sign⟩
    · rwa [Notice.sender,ite_eq_right knd]
    intro vis a c p own first last yes
    have hi : block (F.changed w) i≤block (F.changed w) q :=
      (F.changed w).label_mono (Nat.le_of_lt time)
    have late : a.output<q := by
      apply Nat.lt_of_not_ge
      intro no
      have l : block (F.changed w) q≤block (F.changed w) c.output :=
        (F.changed w).label_mono (Nat.le_trans no own.order)
      exact b.barren _ _ own (by omega) (by omega) yes
    have := source.2.1
    exact clear ⟨vis,a,c,p,(EchoTable.Early.actual b late own).mp yes,by omega,by omega⟩
  have pos : x₀≤q := before
  refine ⟨x₀,past,early,.inl ⟨old,rfl,rfl,rfl,d⟩,Nat.le_refl _,
    (Nat.lt_or_eq_of_le pos).imp id (fun z => ⟨z,old⟩),before,?_,?_,seat,?_,?_,sign⟩
  · rwa [Notice.sender,ite_eq_left old]
  · rw [←same];exact source.2.1
  · rw [old];simp
  · intro no;rw [old] at no;contradiction
end
end GSH.Mixed.Cold
