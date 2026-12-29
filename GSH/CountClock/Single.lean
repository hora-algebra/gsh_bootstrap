module

public import GSH.CountClock.Kept

@[expose] public section

/-!
Separate readings of the opposite exposed ages when there
is one low incidence. Signed short-left values, including
minus one, are kept distinct from every high record.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}

namespace Machine
variable (M : Machine p D U c)
    {t t' : M.T}
variable {M} {l l' w w' : M.Arm}

variable {s : M.Sender} {tgt : M.Receiver}


namespace Contact

theorem left_single (r : M.Contact n z (.long l) tgt)
    (h : M.name l.tag=.inl (d,e)) (no : tgt.inc=none) :
    tgt.age%p.bottom.T=n%p.bottom.T ∧
      ∀ y, p.bottom.opposite M.s n y ↔ tgt.age=y ∧ y≤p.Y := by
  have k : M.Left l := r.send
  have d₀ := k.bottom h
  have u := k.direct d e h
  rw [r.equation]
  refine ⟨p.bottom.counterLeft (g:=tgt.face) p.wide _ d₀,?_⟩
  intro y
  have safe (f : Face) (pos : 0≤f.age M.s) (hy : p.Y<f.age M.s%p.bottom.T) :
      p.bottom.opposite M.s (l.face.sum M.s f z) y ↔ f.age M.s=y ∧ y≤p.Y := by
    refine iff_of_false (p.bottom.longRight p.wide z d₀ hy) ?_
    rintro ⟨rfl,small⟩
    have up := Int.emod_lt_of_pos (f.age M.s) p.bottom.tp
    rw [Int.emod_eq_of_lt pos (by omega)] at hy
    omega
  cases tgt with
  | short x => exact p.bottom.zeroRight p.wide u (Receiver.limit r.receive) d₀ z
  | extra x =>
    apply safe
    · rw [Receiver.face,Face.pAge];exact r.receive.1
    change p.Y<(Receiver.extra (M:=M) x).age%_
    rw [Receiver.other]
    exact p.bottom.safe r.receive.2.2.1
  | long w =>
    rcases M.cases' w.tag with ⟨d',e',k⟩|⟨b,g⟩
    · rw [Receiver.inc,k] at no;cases no
    · have q := (Right.high r.receive b g).span.1
      exact safe w.face (by have := M.s.cp;omega) (Right.notSmall r.receive g)

theorem right_single (r : M.Contact n z s (.long w))
    (h : M.name w.tag=.inl (d,e)) :
    s.age%p.bottom.codeMod=n%p.bottom.codeMod ∧
    s.age%p.bottom.T=(n-p.vcode e)%p.bottom.T := by
  obtain ⟨lo,hi⟩ := Right.bottom r.receive h
  rw [r.equation,←hi]
  exact p.bottom.counterRight (f:=s.face) p.wide z lo

theorem from_short (r : M.Contact n z (.short x) (.long w))
    (h : M.name w.tag=.inl (d,e)) :
    (∀ y, -1≤y → y≤p.Z → n%p.bottom.codeMod=y%p.bottom.codeMod → x=y) ∧
    (∀ i, ¬p.bottom.long i n) := by
  have e := (r.right_single h).1
  rw [Sender.literal] at e
  have l : -1≤x ∧ x≤p.Z := r.send
  exact ⟨fun y a b j => p.bottom.short_unique l.1 l.2 a b (e.trans j),
    fun i k => p.bottom.separated (i:=i) l.1 l.2 (e.trans k)⟩

theorem from_long (r : M.Contact n z (.long l) (.long w))
    (u : M.name l.tag=.inr h) (v : M.name w.tag=.inl (d,e)) :
    (∀ x, -1≤x → x≤p.Z → n%p.bottom.codeMod≠x%p.bottom.codeMod) ∧
    (∀ i, p.bottom.long i n ↔ i=h) := by
  rw [r.equation]
  exact p.bottom.longLeft p.wide z (Right.bottom r.receive v).1 (Left.long r.send u)

end Contact
end Machine
end
end GSH.CountClock

