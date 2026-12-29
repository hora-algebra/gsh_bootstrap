module

public import GSH.Mixed.CurrentHistory
public import GSH.Mixed.NameRecovery
public import GSH.Mixed.CurrentCache
public import GSH.Mixed.RealChoice

@[expose] public section

/-!
The rank and forecast certificate at a genuine unpaid checkpoint
is independent of every possible sender. The sender does not
supply the value of any expired or unsuccessful older request.
-/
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

variable {action : HAction p M V}

structure FreeSeat (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d) (q : Nat)
    (S : RegisterState α M V D₀ b Aux g.d)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (x : Incidence.Program α M V D₀ b Aux g.d)
    (i j : Nat) (action : HAction p M V) : Prop extends Located J E v q S w x where
  free : ¬Busy J E S (x++rest v q) x.length
  clean : Clear E S (x++rest v q)
    (block (F.changed (S.script (x++rest v q))) q)
  noPost : action.post.install=false
  forecast : Archive.Captured E S.start.past (S.script (x++rest v q)) S.first q action.history
  route : Journey (F.line (erase v)) (F.changed (S.script (x++rest v q))) p.hist i j q
  ranks : ∀ r, r<i → RankTrace (F.line (erase v)) s.δ action.history.recent r i j q

namespace Located

theorem nominate (h : Located J E v q S w x)
    (safe : Reserves J) (size : Storage p s.δ s.g) (space : p.hist≤p.L.k)
    (attend : Attend (F.changed v) q) (age : p.hist<block (F.changed v) q)
    (free : ¬Busy J E S (x++rest v q) x.length) (clean : CleanVisit J E v q) :
    ∃ i j action, FreeSeat J E v q S w x i j action := by
  have atQ := h.present attend
  have onScript := h.phase.reached.valid
  have ok : WellFormed L (erase v) := h.phase.word.symm ▸ onScript
  obtain ⟨i,j,k⟩ := h.window safe (Nat.lt_of_lt_of_le (by decide) size.long) space attend age
  obtain ⟨n,read⟩ := k.name (F.measured _ ok) size
  obtain ⟨a,e,recent⟩ := Archive.capture onScript atQ E S.start.past S.first n
  have base : 0<p.L.d := Nat.lt_trans p.L.age p.L.window
  refine ⟨i,j,⟨a,⟨⟨0,base⟩,false,fun _ => T.zero⟩⟩,h,free,?_,rfl,e,k,?_⟩
  · have c := clean _ _ _ h
    rw [beat_read E onScript,h.stamp] at c
    exact c
  simpa only [recent] using read

end Located


end Dossier
end
end GSH.Mixed.Cold

