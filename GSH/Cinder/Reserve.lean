module

public import GSH.Cinder.Script

@[expose] public section

/-!
Selection of a late slot for either kind of post, together
with the literal word tests required for the left germ.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces Terminal
variable {A M V J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {π : CountClock.Plan J H S.tag}
    {d z reach Ys width margin x y m : Int}

variable {e : Line C a} {k : First e} {r : Level k}
    {i : Int} {b j : Nat}

open CountClock
variable {q u v : Int} {N : r.System Y c}
    {l l' w : N.Arm} {src : N.Sender} {tgt : N.Receiver}
    {α : k.Opening} {β : k.Closing} {γ : k.Label}
    {Aux : Type}

variable {s : GSH.Sites.Scale} {ρ : Pitch r.plan}
    {δ : Int} {F : Geom.Run A} {P : Area k} {reserve : Nat} {letter : A}
    {witness : Defaults D M V}

open Mixed.Cold
variable {B₁ B₂ : Geom.Group A} {F₁ F₂ : Geom.Run A}
    {p₁ p₂ : Geom.Prior} {a₁ a₂ : Nat} {w₁ w₂ : Word A}

local notation "R₀" => P.chart N reserve letter
local notation "K₀" => P.control N reserve letter

namespace Calibration
variable {Fields Keys Origins Data : Type} {length : Nat} {μ : Products M}
    {G₀ : Hot.Agenda T p Data Keys Origins Fields e.early.d.toNat}

theorem reserve_slot (c : Capsule X) (small : Listed J) (z : J) :
    ∃ slot : Coding c.Prefix, ∃ (put : J → Fin (slot.size+1))
      (read : Fin (slot.size+1) → J), ∀ x, read (put x)=x := by
  obtain ⟨s⟩ := coding (c.functions.prod small) (c.start,z)
  refine ⟨⟨s.size,fun x => s.put (x,z),fun i => (s.read i).1,?_⟩,
    fun x => s.put (c.start,x),fun i => (s.read i).2,?_⟩
  · intro x
    exact congrArg Prod.fst (s.recover (x,z))
  intro x
  exact congrArg Prod.snd (s.recover (c.start,x))

theorem reserve_phase (G₀ : Hot.Agenda T p Data Keys Origins Fields e.early.d.toNat)
    (ready : G₀.Ready length) (μ : Products M) (P : Area k)
    (lower : Nat) (floor : Int) (a : A)
    (finite : Listed J)
    (set : J → Geom.Tape A M Data e.early.d.toNat) :
    ∃ φ : Phase G₀ length μ P,
      lower<φ.step.budget.m ∧ floor<φ.stage.W ∧
      φ.enlarged.Spacious e.early.d.toNat ∧ Cinder.Rigid φ.step.read set := by
  obtain ⟨c,fix⟩ := Cinder.isolate (G₀.verified ready) finite set
  obtain ⟨cy⟩ := c.cycle ready.outputs
  obtain ⟨bud,more⟩ := Budget.exists_of cy e.early.d.toNat P.τ μ.positive lower
  let z : Motif A e.early.d.toNat := (⟨0,Nat.zero_lt_succ _⟩,fun _ => a)
  obtain ⟨slot,room⟩ := reserve_slot c.C (Cinder.patterns ready.letters _) z
  obtain ⟨r,h,dvd⟩ := next (P.more slot.size) bud floor
  exact ⟨⟨⟨c,cy,bud⟩,slot,r,dvd⟩,more,h,room,fix⟩

end Calibration
end
end GSH.Fixture

