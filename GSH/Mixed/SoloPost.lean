module

public import GSH.Mixed.FreshTable
public import GSH.Mixed.ExactLanding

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


theorem Parted.zero (h : Parted F w v l l' r r') :
    Pay.Tape.cut 1 (F.newer v r')=
      Transport.tape ((r':Int)-r) (Pay.Tape.cut 1 (F.newer w r)) := by
  have pos : 0<p.L.d := Nat.lt_trans p.L.age p.L.window
  funext i
  simp only [Transport.tape,Pay.Tape.cut]
  split
  · next lo =>
    obtain rfl : i=0 := by omega
    have eq := h.entries.post 0
    rw [Nat.add_zero,Nat.add_zero] at eq
    rw [Almanac.newer_visit h.ok (Nat.le_refl _) (Or.inl ⟨rfl,rfl⟩) pos,
      Almanac.newer_visit h.valid (Nat.le_refl _) (Or.inl ⟨rfl,rfl⟩) pos,eq]
    cases e : F.readPost (erase w) r with
    | none => rfl
    | some y => exact congrArg some (Transport.issued _ (.inl y)).symm
  rfl

namespace Dossier
variable {action : HAction p M V}

theorem highAdvance_full :
    erase ((S.highAdvance F action i j x t).script t)=erase (S.script (x++t)) := by
  rw [script,attach,erase_add,returns,highAdvance_text,List.append_assoc]
  simp only [script,attach,erase_add,returns]

theorem highAdvance_first :
    (S.highAdvance F action i j x t).first=S.first+headAt x := by
  rw [first,←erase_head,highAdvance_text,head_advance,erase_head]
  rfl

theorem highAdvance_table
    (perm : Almanac.permitted L (S.script (x++t))) (pos : 0<headAt x) :
    (S.highAdvance F action i j x t).table=Pay.Tape.cut 1
      (F.newer ((S.highAdvance F action i j x t).script t)
        (S.highAdvance F action i j x t).first) := by
  have a : S.first<S.position (x++t) x.length := by
    simp only [position,point,first,gap,List.take_left]
    omega
  unfold highAdvance
  rw [advance_first,single_step_table perm a (show
    (Mandate.high action (.general i j)).aim.general from rfl),List.drop_left]

theorem highAdvance_mark (cut : Canonical x)
    (valid : Almanac.permitted L (S.script (x++t)))
    (rank : RankTrace (F.line (erase (S.script (x++t)))) s.δ action.history.recent
      S.first i j (S.first+headAt x)) (k r : Nat) (m : Nat) (late : i<m) :
    Paid ((S.highAdvance F action k r x t).script t) m ↔ m=j ∨ m=S.first+headAt x := by
  obtain ⟨a,c,d,rfl,rfl,rfl,e⟩ := rank.decode valid cut
  rw [script,highAdvance_past,e.positions]
  have l : headAt S.past<m := by change headAt S.past+headAt a<m at late;omega
  simp only [first] at late ⊢
  exact ⟨fun y => (y.resolve_left (fun z => Nat.not_le_of_lt l z.bounds.2)).resolve_left
    (Nat.ne_of_gt late),fun y => Or.inr (Or.inr y)⟩


end Dossier
end
end GSH.Mixed.Cold

