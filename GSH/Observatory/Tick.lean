module

public import GSH.Observatory.Recovered

@[expose] public section

/-!
One packet sufficient for the projected tape. The final tick
is available already at the pre-level choice of alphabet.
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

namespace Highlights
open RecordView
variable (N : r.System Y c) (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat)

abbrev Alphabet (k : First e) (s : GSH.Sites.Scale) (b : Nat) := Excerpt k s b k.ticks

theorem listed (k : First e) (s : GSH.Sites.Scale) (b : Nat) (v : Listed V) :
    Listed (Alphabet k s b) := Excerpt.listed k s b v (Listed.fin _)

def tick (k : First e) (m : Int) : k.ticks :=
  ⟨(m%k.lens.T).toNat,by
    have a := k.bottom.tp
    have b := Int.emod_lt_of_pos m a
    change (m%k.bottom.T).toNat<k.bottom.T.toNat
    omega⟩

theorem digit (k : First e) (m : Int) : ((tick k m).val:Int)=m%k.lens.T :=
  Int.toNat_of_nonneg (Int.emod_nonneg m (Int.ne_of_gt k.bottom.tp))

theorem same {N : r.System Y c} {w : N.Arm} (h : Linked N w m i) :
    tick k m=tick k i := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [digit,digit]
  exact (Reading.bottom N m).symm.trans (h.raw ▸ Reading.bottom N i)

theorem stable (m : Int) : tick k (m%N.s.period)=tick k m := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [digit,digit]
  exact Int.emod_emod_of_dvd _ (Int.dvd_trans
    (Int.dvd_trans k.bottom.tdiv r.factor) N.s.controls)

def capture (q m : Int) : Alphabet k s b := Excerpt.read s N f b q m (tick k m)


def labels {g : RawScale} (R : Raw A g) : Geom.Run A → Geom.Prior → Alphabet k s b :=
  fun F _ => capture N s f b F.q (F.count R)

theorem saved {g : RawScale} (R : Raw A g) :
    Intervals.Saved (s:=s) (r.circuit N) R (labels N s f b R)
      (fun x => x.extra.1) :=
  Excerpt.saved f R (fun F _ => tick k (F.count R))

theorem periodic (q m : Int) :
    capture N s f b q (m%N.s.period)=capture N s f b q m := by
  rw [capture,capture,stable,Excerpt.stable]

theorem live (q m : Int) :
    ((capture N s f b q m).extra.2.val:Int)=m%k.lens.T := digit k m

end Highlights
end
end GSH.Fixture

