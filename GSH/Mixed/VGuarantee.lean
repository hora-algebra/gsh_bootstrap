module

public import GSH.Mixed.VAcross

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

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {l left right t₀ x₀ y₀ u₀ : Incidence.Program α M V D₀ b Aux g.d}
    {name : VName p} {π : LowPlan p M V}
    {z₀' z₁ z₂ : V} {age : Age p} {letter : RightPacket p M V}
    {price : M → V} {slot₀ slot₁ i₀ j₀ q₀ q₁ k₀ h : Nat}
    {post : Option Nat} {action : HAction p M V}
    {read : ((J.press E A phi).agenda.queries L).Reader}

variable {v' w' : Journal α M (Record D₀ M V b Aux) g.d}
    {cap j' l' m' r' q' a₀ l₀ : Nat}
variable {slot : Nat} {explicit : Explicit p M V} {Δ : Int} {goal : Pay.Goal}
    {recent : Recent p} {m₀ m₁ : Message p} {«recall» : PacketSpec.Recall p M V}
    {row : Row p} {src : Beacon.Past p} {f : Residual p M V}
    {packet : Pay.Packet (Content p M V)}
    {key key' dest key₀ N : Nat}

variable {e : Nat}

variable {place : Position p} {r₁ : Nat}

def Retain (f : Residual p M V) (m : Nat) :=
  match f with
  | .inl _ => True
  | .inr (age,_,_) => m≤age.val

theorem retain_table (ok : (S.advance F t h z₀).start.owner=some f)
    (keep : Retain f m) (within : k≤m) :
    (S.advance F t h z₀).table k=S.aperture F t h z₀ k := by
  change (z₀.next _ (S.install F t h z₀)).owner=_ at ok
  rw [installed_table]
  cases y : S.install F t h z₀ with
  | none => rw [y] at ok;contradiction
  | some child =>
    rw [y] at ok
    cases f with
    | inl e =>
      obtain ⟨_,rfl,_⟩ := installed_H y ok
      rfl
    | inr v =>
      obtain ⟨a,b,c⟩ := v
      obtain ⟨_,_,_,_,_,rfl,_⟩ := installed_V y ok
      rw [carry,Pay.Tape.cut,ite_eq_left (show k<a.val+1 from by change m≤a.val at keep;omega)]

theorem via_kept (rank : name.rank=none) :
    (S.advance F (y++t) y.length (relay name row f)).script t=S.script (y++t) := by
  simpa only [List.drop_left] using kept S F (y++t) y.length
    (z₀:=relay name row f) (by rw [relay,VName.goal,rank];exact nofun)

theorem via_table
    (way : VPath F (S.script (y++t)) r (S.position (y++t) y.length) m)
    (good : Almanac.permitted L (S.script (y++t)))
    (past : S.first<r) (rank : name.rank=none) (limit : m<name.count.val)
    (size : k<p.L.d) (within : k≤m) :
    S.aperture F (y++t) y.length (relay name row f) k =
      F.newer (S.script (y++t)) (S.position (y++t) y.length) k := by
  have low := (via_width name row f).2 rank
  have a : Adequate F S (y++t) r := fun e => (Nat.not_le_of_lt past e).elim
  rw [aperture,Pay.Tape.cut,ite_eq_left (by omega)]
  exact a.access way good size within


end Dossier
end
end GSH.Mixed.Cold

