module

public import GSH.Mixed.Batch

@[expose] public section

/-!
The complete earlier ordinary comparison at a fresh launch.
A history transferred at a visit splits these comparisons
exactly at that visit. The history of the replaced part can
be synthetic.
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

variable {a c z : PortRef α M V D₀ b Aux g.d}
namespace Archive


variable {h h' : Replacement p}

def avoid (E : Ledger F) (w : Journal α M (Record D₀ M V b Aux) g.d)
    (i k : Nat) (m : Message p) : Prop :=
  ∀ a, looks E w k a → block (F.changed w) i≤block (F.changed w) k+capacity p →
    ((slotRole a.kind ↔ m.isSlot) ∨
      block (F.changed w) k+E.times.near<block (F.changed w) i) →
      ¬Beacon.Signed U a m.column

def allows (E : Ledger F) (h : Replacement p)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (r i : Nat) (m : Message p) : Prop :=
  archival U E.times.near h r (block (F.changed w) i-block (F.changed w) r) m ∧
    ∀ k, r≤k → k<i → avoid E w i k m

theorem Captured.test (u : Captured E h w r q h') (prior : r≤q) (after : q≤i)
    (m : Message p) : allows E h' w q i m ↔ allows E h w r i m := by
  unfold allows
  have lo : block (F.changed w) r≤block (F.changed w) q := (F.changed w).label_mono prior
  have hi : block (F.changed w) q≤block (F.changed w) i := (F.changed w).label_mono after
  rw [Copied.test u,show block (F.changed w) q-block (F.changed w) r+

      (block (F.changed w) i-block (F.changed w) q)=
      block (F.changed w) i-block (F.changed w) r by omega]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    refine ⟨a,?_⟩
    intro k early l
    by_cases z : q≤k
    · exact c k z l
    have le : block (F.changed w) k≤block (F.changed w) q :=
      (F.changed w).label_mono (by omega)
    intro d kd t u
    refine b (block (F.changed w) q-block (F.changed w) k) d
        ⟨k,early,by omega,by omega,kd⟩ (by omega) ?_
    exact u.imp id (by omega)
  rintro ⟨a,b⟩
  refine ⟨⟨a,?_⟩,fun k e => b k (Nat.le_trans prior e)⟩
  rintro e d ⟨k,early,l,eq,kd⟩ t u
  exact b k early (by omega) d kd (by omega) (u.imp id (by omega))

def Typed (E : Ledger F) := ∀ t i, ¬slotRole (E.voice.row t i).kind

theorem typed {H Z : Type} {K : GSH.Dispatch.Service T p}
    {P : GSH.Pinning.Config Z K.n K.τ}
    {S : GSH.Dispatch.Station K P}
    {B : Board K H (Record D₀ M V b Aux) g.d}
    {prompt : F.Prompt S B} (eq : E.voice=F.voices U prompt) :
    Typed E := by
  unfold Typed
  rw [eq]
  intro t i
  exact id

theorem low_role (a : PortRef α M V D₀ b Aux g.d) : slotRole a.row.kind := by
  unfold PortRef.row Record.row
  split <;> trivial

def visits (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d) (r i : Nat) : Prop :=
  ∀ k, r≤k → k<i → Attend (F.changed w) k →
    block (F.changed w) i≤block (F.changed w) k+capacity p →
    (¬(E.announce w i).isSlot ∨
      block (F.changed w) k+E.times.near<block (F.changed w) i) →
    ¬Beacon.Signed U (E.voice.row (erase w) k) (E.announce w i).column

theorem complete (typed : Typed E) (ok : Almanac.permitted L w) :
    allows E h w r i (E.announce w i) ↔
    E.permittedStart h r w r i ∧ visits E w r i := by
  simp only [allows,Ledger.permittedStart,Ledger.archive,ok,true_and]
  constructor
  · rintro ⟨u,y⟩
    refine ⟨⟨u,?_⟩,?_⟩
    · rintro ⟨k,l,_,_,e,x,w₀,a,b₀,sign⟩
      obtain ⟨z,d,rfl,rfl⟩ := PortRef.reads_norm b₀
      exact y _ l e _ (.inr ⟨z,d,rfl,rfl⟩) x
        (w₀.imp (fun hi => iff_of_true (low_role _) hi) id) sign
    intro k l e p x w₀
    exact y _ l e _ (.inl ⟨p,rfl⟩) x (w₀.imp (fun hi => iff_of_false (typed _ _) hi) id)

  rintro ⟨⟨u,y⟩,v⟩
  refine ⟨u,?_⟩
  rintro k l e d (⟨p,rfl⟩|⟨a,b,rfl,rfl⟩) x w₀ sign
  · exact v _ l e p x (w₀.imp (fun k h => typed _ _ (k.mpr h)) id) sign
  exact y ⟨_,l,Nat.le_of_lt e,ok,e,x,w₀.imp (fun k => k.mp (low_role _)) id,
    a.norm,b.norm F.length_pos,sign⟩

end Archive
end
end GSH.Mixed.Cold
