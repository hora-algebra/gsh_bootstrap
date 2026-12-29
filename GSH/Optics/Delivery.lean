module

public import GSH.Optics.Match

@[expose] public section

/-!
At every count above the low threshold both data names
and the independent title of the agreement are free.
The exact mate offset and right tick are fixed separately.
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

namespace Reading

structure Delivered (N : r.System Y c) (m : Int) (α : k.Opening)
    (ω : Incidence.Closing D M V) (post : k.post) (j : k.offsets) (title : Y) (l w : N.Arm) : Prop
    extends N.Diagonal m (N.s.pads m) (.inl (α,k.closer ω post j m)) l w where
  chosen : (N.data l.tag).extras=title
  wide : N.Deep m l w

namespace Delivered
variable {ω : Incidence.Closing D M V} {post : k.post} {j₀ : k.offsets} {title : Y}
    (h : Delivered N m α ω post j₀ title l w)
include h

theorem right_title : (N.data w.tag).extras=title := by rw [←h.same,h.chosen]

theorem time :
    l.face.age N.s%k.lens.T=0 ∧ w.face.age N.s%k.lens.T=m%k.lens.T :=
  ⟨left_tick h.left h.primary,(right_tick h.right h.other).trans (k.correct ..)⟩

theorem leads :
    98*N.s.base<l.face.age N.s ∧ l.face.age N.s<(N.s.Z+2)*N.s.base ∧
    98*N.s.base<w.face.age N.s ∧ w.face.age N.s<(N.s.Z+2)*N.s.base := by
  obtain ⟨a,b⟩ := (h.left.direct _ _ h.primary).span
  exact ⟨a,b,(h.right.direct _ _ h.other).span⟩

theorem readback : receipt N w=direct N m :=
  (paid h.toPair h.contact.equation).symm

end Delivered


theorem supplies (N : r.System Y c) (m : Int) (wide : 200≤N.s.theta m)
    (α : k.Opening) (ω : Incidence.Closing D M V) (post : k.post) (j : k.offsets) (title : Y) :
    N.Supply fun v => ∃ l w, l.tag=v ∧ Delivered N m α ω post j title l w := by
  apply (N.low_supply m wide α (k.closer ω post j m) (k.correct ..) title).mono
  rintro v ⟨d,l,w,x,h,g⟩
  exact ⟨l,w,x,h,by rw [x,d],g⟩

theorem deliver (N : r.System Y c) (many : 9<c) (m : Int) (wide : 200≤N.s.theta m)
    (α : k.Opening) (ω : Incidence.Closing D M V) (post : k.post) (j : k.offsets) (title : Y) :
    ∃ l w, Delivered N m α ω post j title l w := by
  obtain ⟨_,l,w,_,h⟩ := (supplies N m wide α ω post j title).first many
  exact ⟨l,w,h⟩

end Reading
end
end GSH.Fixture

