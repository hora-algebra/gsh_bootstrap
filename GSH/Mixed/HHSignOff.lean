module

public import GSH.Mixed.HHFinalSign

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

variable {o : Ticket p M V} {d₁ : Bid p M V} {e : EarlierOrder p M V}
    {θ : StoredOrder p M V} {role : Control.Role} {origin close anchor hit : Nat}
    {B₁ : Booklet p β D V}

variable {h i₀ key y₀ p₀ : Nat}
namespace Dossier


structure SignOff (J : Dispatching F) (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d) (u : Start p M V)
    (r i k : Nat) (o : Ticket p M V) : Prop where
  ok : Almanac.permitted L w
  past : r≤i
  slot : (E.announce w i).isSlot
  allows : Archive.allows E u.past w r i (E.announce w i)
  call : J.all w i k=some o
  early : i≤k
  bound : k≤headAt w
  regular : o.plan.valid
  closes : o.plan.aim.Closes (F.changed w) k
  window : block (F.changed w) (headAt w)≤block (F.changed w) i+E.times.terminal
  ahead : endSignal E w i (E.closeAt w i)


namespace Speaker
variable (k₀ : Speaker E S t key .slot i j)
include k₀

theorem checksAtEnd (ok : Almanac.permitted L (S.script t))
    (z : J.applyFor E S.past S.start t key t.length d₀)
    (one : One t) (sealed : Through t) (done : d₀.plan.mode=Pay.Mode.terminalV) :
    endSignal E (S.script t) i j ↔
      ∀ l, ((S.sample J E t).notice l).present →
        ¬(S.sample J E t).FutureRefusal E.times U key l := by
  constructor
  · intro good l present bad
    cases l with
    | zero => exact (Nat.not_lt_zero _) bad.1
    | succ l =>
      have gap := Archive.heard present
      obtain ⟨a,b,fail⟩ := (k₀.finalRefusal ok z one sealed done gap).mp bad
      exact fail (good _ a b)
  intro free l gt slot
  have lo : S.first≤l := Nat.le_trans k₀.left.1
    (Nat.le_trans k₀.left.2.1 (Nat.le_of_lt gt))
  obtain ⟨yes,hi⟩ := slot_live slot
  let j₀ := localAt S.past t l
  obtain ⟨gap,eq⟩ := receives (w:=S.past) (t:=t) lo hi
  change FirstGap t j₀ at gap
  change S.position t j₀=l at eq
  apply Classical.byContradiction
  intro no
  apply free (j₀+1)
  · rw [Archive.query gap,eq];exact yes
  apply (k₀.finalRefusal ok z one sealed done gap).mpr
  rw [eq]
  exact ⟨gt,slot,no⟩

end Speaker

end Dossier
end
end GSH.Mixed.Cold

