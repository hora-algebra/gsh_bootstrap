module

public import GSH.Observatory.Tick

@[expose] public section

/-!
Agreement on any two real left alternatives restores the
complete symbol. Its projection is independent of all earlier
history and of the actual count beyond this symbol.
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


def project (q : Int) (w : N.Arm) : Alphabet k s b :=
  capture N s f b q (Excerpt.chosen N w)

variable {N s} {w l : N.Arm}

theorem equal (fits : Fits k s) (q : Int) (h : Linked N w m i) :
    capture N s f b q m=capture N s f b q i := by
  rw [capture,capture,same h]
  exact Excerpt.replay _ _ h fits q _

theorem recovered (fits : Fits k s) (h : N.Pair l w) (right : N.low w.tag)
    (eq : m=l.face.sum N.s w.face z) (q : Int) :
    capture N s f b q m=project N s f b q w := by
  have a : Excerpt.Possible N w m := ⟨_,_,h,eq⟩
  have yes : ∃ i, Excerpt.Possible N w i := ⟨m,a⟩
  have ok : Excerpt.Possible N w (Excerpt.chosen N w) := by
    rw [Excerpt.chosen,dite_eq_left yes];exact yes.choose_spec
  exact equal f b fits q ⟨right,a,ok⟩

theorem natural (fits : Fits k s) (h : N.Pair l w) (right : N.low w.tag)
    {g : RawScale} {R : Raw A g} {p : Geom.Prior}
    (eq : (F.count R:Int)=l.face.sum N.s w.face z) :
    labels N s f b R F p=project N s f b F.q w :=
  recovered _ _ fits h right eq _

end Highlights
end
end GSH.Fixture

