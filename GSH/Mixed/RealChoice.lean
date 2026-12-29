module

public import GSH.Mixed.Decision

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

namespace Dossier

variable {packet : Pay.Packet (Content p M V)} {live : 0<count (F.changed v)}
    {history : Nat → Nat → Option Nat}


variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {explicit : Explicit p M V} {bank : Pay.Tape (Content p M V)}
    {hit : Int} {child : Pay.Owner (Content p M V)}


variable {i' j' : Nat}
    {w' : Journal α M (Record D₀ M V b Aux) g.d} {d₁ : Bid p M V}


variable {r₁ r₂ : Award}


variable {fin : F.Final} {hv : Listed V}
  {s₀ : GSH.Control.Scales} {Θ η : Nat}
open GSH.Dispatch GSH.Opportunity



def readyRight (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d)
    (live : 0<count (F.changed v)) (history : Nat → Nat → Option Nat)
    (q : Nat) (post : Option Nat) :=
  DataAt J E v live history q post ∧ CleanVisit J E v ((visits F v live history).time q)

theorem Entire.real_choice (fin : F.Final) (hv : Listed V)
    (res : Reserves J) (h : Entire J E v) (b₀ : Bounds p s₀ Θ η)
    (cat : Beacon.Catalog p)
    (pace : 4*(E.times.near+23)≤E.radius) (old : 0<i)
    (room : (visits F v live history).cost s.δ 0+110*(p.L.H*s.δ)≤
      (visits F v live history).cost s.δ i)
    (inside : i+sweep p E.times.near+1+E.times.terminal<count (F.changed v))
    (timing : width E.times.near≤s₀.K) (long : 100*s₀.K≤10*p.L.H) :
    ∃ q, i≤q ∧ q≤i+sweep p E.times.near ∧ ∃ j post,
      Chosen cat U (visits F v live history) (selection J E v s₀ Θ η)
        (terms J E v fin hv) s.δ E.times.near j q post ∧
        readyRight J E v live history q post := by
  obtain ⟨q,a,k,r,g⟩ := h.find_ready fin hv old pace (by omega)
  obtain ⟨post,m,e⟩ := h.receiving r (by omega) (by omega) live history

  have l : q≤(visits F v live history).last :=
    path.inside.mpr (show q<count (F.changed v) by omega)
  obtain ⟨j,u⟩ := Beacon.sender (B:=selection J E v s₀ Θ η)
    cat U (F.measured _ h.segment.1) l
    (Nat.le_trans room ((visits F v live history).monotone s.δ a l))
    timing long (fun _ _ y _ => h.linked fin hv res b₀ (Nat.le_trans y l))
  exact ⟨q,a,k,j,post,⟨u,l,m⟩,e,g⟩

end Dossier
end
end GSH.Mixed.Cold

