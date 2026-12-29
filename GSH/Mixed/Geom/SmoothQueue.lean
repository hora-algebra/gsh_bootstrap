module

public import GSH.Mixed.Geom.SmoothDispatch

@[expose] public section

/-! Ordinary tests of old proposals on every prefix completion. -/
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

variable {o : Ticket p M V} {d₁ : Bid p M V} {d₂ e : EarlierOrder p M V}
    {θ : StoredOrder p M V}
namespace Queue


namespace Smoothed
variable (h : SmoothSite F r w v q) (atQ : Attend (F.changed w) q)
include h atQ
variable (prompt : F.SmoothPrompt J.S J.B) (voice : E.voice=F.voices U J.prompt)
include prompt voice


theorem signed_part (pos : r≤j) (yes : signed E w q j e) :
    signed E v q j e := by
  intro i gt lt
  have lo : r≤i := by rcases gt with a|⟨a,_⟩ <;> omega
  have a := Archive.before_visit atQ lt
  obtain ⟨present,col⟩ := E.smooth_column h prompt voice lo lt (.inr a)
  have z := yes i gt lt
  simp only [expects,present,col,crossed,E.smooth_slots h lt,
    h.same_block (Nat.le_refl _),h.same_block (Nat.le_of_lt lt)] at z
  exact z

theorem earlier_test (pos : r≤i) (lt : i<q)
    (g : Archive.allows E u.past w r i (E.announce w i)) :
    Archive.allows E u.past v r i (E.announce v i) := by
  have done := Archive.before_visit atQ lt
  obtain ⟨_,col⟩ := E.smooth_column h prompt voice pos lt (.inr done)
  have sl := E.smooth_slots h lt
  constructor
  · have z := g.1
    simp only [archival,pastNeeded,col,sl,h.same_block (Nat.le_of_lt lt),
      h.same_block (Nat.le_of_lt (Nat.lt_of_le_of_lt pos lt))] at z
    exact z
  intro k low high a look life test
  have early := Nat.lt_trans high lt
  have past : Archive.looks E w k a := by
    rcases look with ⟨on,rfl⟩|⟨b,g,m,rfl⟩
    · have use := (h.same_visit (Nat.le_of_lt early)).mpr on
      exact .inl ⟨use,(h.fixed prompt voice low use (Archive.before_visit atQ early)).1.symm⟩
    exact .inr ⟨b,g.from_smooth h.same.symm (m ▸ early),m,rfl⟩
  have y := g.2 k low high a past
  rw [h.same_block (Nat.le_of_lt lt),h.same_block (Nat.le_of_lt early),sl,col] at y
  exact y life test

theorem incoming_part (pos : r≤q) (yes : incoming E w r q u e) :
    incoming E v r q u e := by
  obtain ⟨role,win,start,test⟩ := yes
  unfold window at win
  rw [h.same_block pos,h.same_block (Nat.le_refl _)] at win
  exact ⟨role,win,start,signed_part h atQ prompt voice (Nat.le_refl _) test⟩

theorem opening_part (tuned : Tuned E) (large : 10^6≤E.times.near)
    (pos : r≤i) (yes : opening E w r q i u σ e) :
    opening E v r q i u σ e := by
  obtain ⟨lt,role,win,check,t,fin,sig⟩ := yes
  have lo : r≤E.closeAt w i := Nat.le_trans pos ((E.range (w:=w) (i:=i)
    (Nat.le_trans (Nat.le_of_lt lt) (by rw [←erase_head];exact h.same.lengths.1))).1)
  have old := Archive.before_visit atQ lt
  have sl := E.smooth_slots h lt
  have equal : E.closeAt w i=E.closeAt v i ∧ E.closeAt w i<q ∧
      (E.announce w i).row=(E.announce v i).row ∧
      (E.announce w i).life=(E.announce v i).life := by
    by_cases k : (E.announce w i).isSlot
    · obtain ⟨a,c,rfl,k₀⟩ := t k
      have kv := k₀.smooth h tuned large pos
      rw [(E.low_at h.first k₀.1).1,(E.low_at h.second kv.1).1,
        (E.low_at h.first k₀.1).2,(E.low_at h.second kv.1).2]
      exact ⟨rfl,k₀.order,rfl,rfl⟩
    rw [E.plain k,E.plain ((not_congr sl).mp k),E.smooth_high h prompt voice pos k old]
    exact ⟨rfl,lt,rfl,rfl⟩

  obtain ⟨eq,earlier,row,life⟩ := equal
  refine ⟨lt,?_,?_,earlier_test h atQ prompt voice pos lt check,?_,?_,?_⟩
  · unfold kind at role ⊢
    rwa [←sl]
  · unfold window at win ⊢
    rw [←(E.smooth_column h prompt voice pos lt (.inr old)).1,←h.same_block (Nat.le_of_lt lt),
      ←h.same_block (Nat.le_refl _),←life,←row]
    exact win
  · intro k
    obtain ⟨a,c,g,k⟩ := t (sl.mpr k)
    exact ⟨a,c,g,k.smooth h tuned large (by omega)⟩
  · rw [h.same_block (Nat.le_of_lt earlier),h.same_block (Nat.le_refl _),eq] at fin
    exact fin
  · rw [←eq]
    exact signed_part h atQ prompt voice lo sig

end Smoothed

end Queue
end
end GSH.Mixed.Cold

