module

public import GSH.Mixed.Mirror

@[expose] public section

/-! Continuity of the first hit through a spelling change. -/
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

variable {o : Ticket p M V} {d₁ : Bid p M V} {e : EarlierOrder p M V}
    {θ : StoredOrder p M V} {role : Control.Role} {origin close anchor hit : Nat}
    {B₁ : Booklet p β D V}

variable {h i₀ key y₀ p₀ : Nat}
namespace Dossier


theorem Granted.before_gap (p₀ : S.Granted J E t key k d₀)
    (seg : One t) (end₀ : FirstGap t i) (earlier : k≤i) : d₀.plan.mode≠Pay.Mode.terminalV := by
  intro z
  obtain ⟨l,r⟩ := p₀.end_eq z
  have e := end₀.clear seg
  rw [List.take_of_length_le (by omega),r.count] at e
  contradiction

namespace Mirror
variable (z₁ : Mirror J E S t S₁ t' q)
include z₁

theorem encountered (op : Operative J E) (a : S₁.Granted J E t' key k d₀)
    (end₀ : FirstGap t' j) (earlier : k≤j) (before : S₁.position t' j≤q)
    (_i₀ : FirstGap t i) (eq : S.position t i=S₁.position t' j) :
    ∃ a l, S.Granted J E t a l d₀ ∧ l≤i ∧ (k<j → l<i) := by
  have normal := a.before_gap z₁.target.one end₀ earlier
  have e : S₁.position t' k≤S₁.position t' j := point_order _ _ earlier
  have point := Nat.le_trans e before
  obtain ⟨g,v₀⟩ := z₁.symm.exists_hit point
  obtain ⟨key',pay⟩ := z₁.symm.charged op a normal point g v₀
  refine ⟨key',_,pay,Nat.le_of_not_gt (fun l => ?_),?_⟩
  · have f : S.position t i<S.position t (localAt S.past t (S₁.position t' k)) := point_strict _ g l
    omega
  intro b
  have f : S₁.position t' k<S₁.position t' j := point_strict _ end₀ b
  rw [v₀,←eq] at f
  exact Nat.lt_of_not_ge (fun bad => Nat.not_le_of_gt f (point_order _ _ bad))

theorem silence (op : Operative J E) (u₀ : FirstGap t i) (v₀ : FirstGap t' j)
    (same : S.position t i=S₁.position t' j) (before : S.position t i≤q)
    (no : S.Quiet J E t (i+1)) : S₁.Quiet J E t' (j+1) := by
  intro key k d a e
  obtain ⟨_,_,z,l,_⟩ := z₁.encountered op a v₀ (by omega) (same ▸ before) u₀ same
  exact no z (by omega)

theorem paid (op : Operative J E) (a : S.Due J E t key i d₀)
    (normal : d₀.plan.mode≠Pay.Mode.terminalV) (before : S.position t i≤q)
    (end₀ : FirstGap t' j) (eq : S.position t i=S₁.position t' j) :
    ∃ key', S₁.Due J E t' key' j d₀ := by
  obtain ⟨l,e⟩ := z₁.charged op a.1 normal before end₀ eq
  refine ⟨l,e,?_⟩
  intro key k d b f
  obtain ⟨_,_,z,_,l⟩ := z₁.encountered op b end₀ (by omega) (eq ▸ before)
    (a.1.ordinary normal).1 eq
  exact a.2 z (l f)

end Mirror

end Dossier
end
end GSH.Mixed.Cold

