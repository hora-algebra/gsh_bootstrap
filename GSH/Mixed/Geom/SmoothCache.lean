module

public import GSH.Mixed.Geom.SmoothRecords

@[expose] public section

/-! Reading the post cache at an arbitrary point of the common
prefix. The point need not itself be a visit. -/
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


open Dossier
variable {i₁ : Nat}

theorem SmoothSite.post_exact (h : SmoothSite F r w v q)
    (le : i≤q) {x : Cached p M V} (yes : F.readPost (erase w) i=some x) :
    F.readPost (erase v) i=some x := by
  obtain ⟨_,_,_,c,u,b,h₁,e,rfl⟩ := Almanac.post_valid yes
  have other := u.from_smooth h.same (Nat.lt_of_lt_of_le h₁ le)
  have k := ((h.raw.pick c.output).eq (e ▸ le)).symm.trans e
  have k' : i<(F.line (erase v)).bound := Nat.lt_of_le_of_lt le h.later
  exact k ▸ (Almanac.post_exact (F:=F) h.second other b (k.symm ▸ k'))

theorem SmoothSite.same_entry (h : SmoothSite F r w v q) (le : i≤q) :
    F.readPost (erase w) i=F.readPost (erase v) i :=
  option_eq (fun _ => ⟨h.post_exact le,h.symm.post_exact le⟩)

theorem SmoothSite.same_elapsed (h : SmoothSite F r w v q) (le : i≤j) (k : j≤q) :
    elapsed (F.changed w) i j=elapsed (F.changed v) i j := by
  simp only [elapsed,h.same_block (Nat.le_trans le k),h.same_block k,h.same_visit k]


namespace SmoothSite
variable (h : SmoothSite F r w v q)
include h
theorem age_iff (lo : i≤j) (le : j≤q) :
    AtAge (F.changed w) i j m ↔ AtAge (F.changed v) i j m := by
  simp only [AtAge,h.same_visit (Nat.le_trans lo le),h.same_elapsed lo le]

theorem send_post (hi : j≤q) {x : Pay.Packet (Content p M V)} (yes : F.newer w j m=some x) :
    F.newer v j m=some x := by
  obtain ⟨i,z,_,k,le,a,b,rfl⟩ := Almanac.witnessed yes
  rw [Almanac.newer_visit h.second le ((h.age_iff le hi).mp a) k,h.post_exact (Nat.le_trans le hi) b]
  rfl

theorem same_newer (hi : j≤q) : F.newer w j=F.newer v j :=
  funext fun _ => option_eq fun _ => ⟨h.send_post hi,h.symm.send_post hi⟩



end SmoothSite
end
end GSH.Mixed.Cold

