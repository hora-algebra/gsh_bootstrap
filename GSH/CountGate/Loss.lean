module

public import GSH.CountGate.Test

@[expose] public section

/-!
The right counts of all extra positions remain legal after
a rejection. In particular it is enough to seek positive
placements in one fixed group unless the whole backup
band is available, independently of any later sparsity.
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

open Mix
variable {i f : X} {g : Group}

theorem ordinary_loss (t : M.banOrd n) (near : -p.Z≤y-n ∧ y-n≤p.Z)
    (lo : 0≤y) (hi : y≤1500*M.s.base) : (Receiver.extra (M:=M) y).valid := by
  obtain ⟨⟨v,r⟩,a⟩ := t
  have := M.nearStep
  have := p.bottom.tp
  exact ⟨lo,hi,Gates.safe_band (p.central v) p.bottom.tp (room p) (r.mono (by omega)) near,
    M.window.ordinary_loss a (by omega) (by omega)⟩

theorem backup_extra (t : M.backup n) (near : -p.Z≤y-n ∧ y-n≤p.Z)
    (lo : 0≤y) (hi : y≤1500*M.s.base) : (Receiver.extra (M:=M) y).valid := by
  obtain ⟨⟨v,r⟩,a⟩ := t
  have := M.nearStep
  exact ⟨lo,hi,Gates.safe_band (p.central v) p.bottom.tp (room p) r near,
    M.window.backup a (by omega) (by omega)⟩

theorem positive_loss (u : M.Left l) (d : M.name l.tag=.inr h)
    (eq : l.face.age M.s+y=n) (lost : M.banPair y i (p.tag h)) :
    (∃ v, Carry.Close p.bottom.T n (p.tint v) (p.bottom.T/30)) ∧
    ∀ s, Compare.checked s → M.window.except s≠some (p.exposed h) →
      M.window.test s ((Panes.Frame.slide M.s).R n) 19 := by
  have proj : M.window.book.tag l.tag=.inr (p.exposed h) := by rw [M.raw,d];rfl
  refine ⟨⟨_,Gates.color_backup eq (u.code d).2.2 lost.1⟩,?_⟩
  exact fun _ => M.window.positive_loss u.localize.1 proj (u.high h d) u.comp eq lost.2

def clear (M : Machine p D U c) (n : Int) (g : Group) :=
  Compare.exclude (M.report n)≠some g ∧
    ∀ (l : M.Arm) (h : H) (y : Int), M.Left l → M.name l.tag=.inr h → p.exposed h=g →
      l.face.age M.s+y=n → ∀ i, ¬M.banPair y i (p.tag h)

theorem clear_choice (t : ¬M.backup n) : ∃ g, M.clear n g := by
  by_cases e : ∃ v, Carry.Close p.bottom.T n (p.tint v) (p.bottom.T/30)
  · have k := mt (And.intro e) t
    obtain ⟨s,b⟩ := not_forall.mp k
    obtain ⟨g,z⟩ := small_avoid ((Screen.single (Compare.exclude (M.report n))).or
      (Screen.single (M.window.except s))) (by decide)
    refine ⟨g,fun r => z (.inl r),?_⟩
    intro l h y u d eg eq i lost
    apply b
    intro r
    exact (positive_loss u d eq lost).2 _ r (by rw [eg]; exact fun f => z (.inr f))
  · obtain ⟨g,z⟩ := small_avoid (Screen.single (Compare.exclude (M.report n))) (by decide)
    refine ⟨g,z,?_⟩
    intro l h y u d _ eq i lost
    exact e (positive_loss u d eq lost).1

end Machine
end
end GSH.CountClock
