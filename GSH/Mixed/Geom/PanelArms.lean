module

public import GSH.Mixed.Geom.PanelRead

@[expose] public section

/-! The one-sided missing arm has a bounded top even in
positive mode. Consequently no exposed pair in a single
incidence exhausts a whole turn. -/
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


open Geom Geom.Tape Cold Machine
variable {g : RawScale} {R : Raw A g} {W : Geom.Control R} {pin : Pins W}
    {word word' : Word A} {j₀ i₀ a₀ c₀ n₀ h₀ b₀ : Nat} {C₀ : Code A M}
    {o : Run A → Prior → Incidence.Record D M V b Aux}
    {t : Incidence.Program A M V D b Aux g.d}
    {A₀ : Almanac T R s C₀ h₀ (Incidence.Record D M V b Aux)}
    {Z : Panel W word T t} {Q B : Group A}


namespace PanelRead

theorem east_low (ok : tgt.valid) (none₀ : tgt.inc=none) : tgt.face.top≤1500 := by
  cases tgt with
  | short _ => exact (Receiver.blank ok rfl).2.2
  | extra _ => exact (Receiver.blank ok rfl).2.2
  | long w =>
    rcases N.cases' w.tag with ⟨_,_,d⟩|⟨_,h⟩
    · rw [Receiver.inc,d] at none₀
      cases none₀
    exact (Machine.Right.high ok _ h).top.2

theorem west_low (ok : src.valid) (none₀ : src.inc=none) : src.face.top≤1500 := by
  cases src with
  | short _ => exact Int.le_trans (Int.le_of_eq (Sender.limit ok).bound.2) (by decide)
  | long l =>
    rcases N.cases' l.tag with ⟨_,_,d⟩|⟨_,h⟩
    · rw [Sender.inc,d] at none₀
      cases none₀
    exact Int.le_trans (Int.le_of_eq (Machine.Left.high ok _ h).zero) (by decide)

variable (data : PanelRead N W witness o) (group : B.Good W word)
include data group

theorem contact (ok : src.valid) (ok' : tgt.valid)
    (x : src.age=B.x) (y : tgt.age=B.y) :
    N.Contact (B.run.count R) B.z src tgt := by
  refine ⟨ok,ok',?_⟩
  rw [x,y,←data.raw.period,group.2,Int.natCast_add,Int.natCast_add,Int.natCast_mul]


theorem sender (ok : N.Left l) (name : N.name l.tag=.inl (α,β))
    (ok' : tgt.valid) (no : tgt.inc=none)
    (x : l.face.age N.s=B.x) (y : tgt.age=B.y) : Group.Sender W word B := by
  have eq := Reading.from_left (data.contact group (src:=.long l) ok ok' x y) name no
  have large := ok.direct _ _ name
  have short : l.face.age N.s+tgt.age<N.s.period :=
    large.under (Receiver.bound ok') (east_low ok' no)
  rw [x,y,←data.raw.period] at short
  have := large.span.1
  rw [x,←data.raw.base] at this
  refine ⟨group,by omega,by omega,?_,?_⟩
  · apply (Kind.sides _).mpr
    left
    rw [data.kind,Reading.left_flag,eq]
    rfl
  unfold Group.Free
  rw [data.kind,Reading.right_flag,eq]
  rfl

theorem receiver (ok : src.valid) (no : src.inc=none)
    (ok' : N.Right w) (name : N.name w.tag=.inl (α,β))
    (x : src.age=B.x) (y : w.face.age N.s=B.y) : Group.Receiver W word B := by
  have eq := Reading.from_right (data.contact group (tgt:=.long w) ok ok' x y) name no
  have large := ok'.direct _ _ name
  have short : src.age+w.face.age N.s<N.s.period :=
    large.under (Sender.bound ok) (west_low ok no)
  rw [x,y,←data.raw.period] at short
  have := large.span.1
  rw [y,←data.raw.base] at this
  refine ⟨group,by omega,by omega,?_⟩
  rw [data.kind,Reading.right_flag,eq]
  rfl

end PanelRead
end
end GSH.Fixture

