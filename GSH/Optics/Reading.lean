module

public import GSH.Fixture.Initial

@[expose] public section

/-!
A low count need only be projected to the left and right names,
its bottom residue and one exact-age detector. Both genuine
agreements and the literal replay on their right provide it.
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

structure Reading {e : Line C a} (k : First e) where
  names : Counter.Status k.Opening k.Closing
  residue : Int
  detects : Int → Prop

namespace Reading

def direct (N : r.System Y c) (m : Int) : Reading k :=
  ⟨N.table.read m, m%r.W, k.bottom.opposite N.s m⟩

def receipt (N : r.System Y c) (w : N.Arm) : Reading k :=
  ⟨N.answer w,(N.data w.tag).n₀,N.detected w⟩

theorem paid (f : N.Pair l w) (j : m=l.face.sum N.s w.face z) :
    direct N m=receipt N w := by
  unfold direct receipt
  have a : m%r.W=(N.data w.tag).n₀ := f.bot j
  have d : k.bottom.opposite N.s m=N.detected w := funext fun y => propext (f.detects j y)
  rw [f.answer j,a,d]

theorem same (f : N.Pair l w) (j : m=l.face.sum N.s w.face z)
    (g : N.Pair l' w) (k₀ : i=l'.face.sum N.s w.face v) :
    direct N m=direct N i := (paid f j).trans (paid g k₀).symm

theorem bottom (N : r.System Y c) (m : Int) :
    (direct N m).residue%k.bottom.T=m%k.bottom.T :=
  Int.emod_emod_of_dvd _ (Int.dvd_trans k.bottom.tdiv r.factor)

theorem code (N : r.System Y c) (m : Int) :
    (direct N m).residue%k.bottom.codeMod=m%k.bottom.codeMod :=
  Int.emod_emod_of_dvd _ (Int.dvd_trans k.bottom.cdiv r.factor)

theorem adjust (N : r.System Y c) (m t : Int) :
    ((direct N m).residue-t)%k.bottom.T=(m-t)%k.bottom.T :=
  Mix.Residues.congr_sub (bottom _ _) rfl

theorem direct_mod (N : r.System Y c) (m : Int) :
    direct N (m%N.s.period)=direct N m := by
  have p : r.W∣N.s.period := N.s.controls
  have z : k.bottom.T∣N.s.period :=
    Int.dvd_trans (Int.dvd_trans k.bottom.tdiv r.factor) p
  have d : k.bottom.opposite N.s (m%N.s.period)=k.bottom.opposite N.s m := by
    funext y
    rw [Counter.Bottom.opposite,Counter.Bottom.opposite,Counter.Scale.detects,
      Counter.Scale.detects,(N.s.decays m).1,(N.s.decays m).2.1,
      Int.emod_emod_of_dvd m z]
  unfold direct
  rw [←N.table.stable,Int.emod_emod_of_dvd m p,d]

end Reading
end
end GSH.Fixture

