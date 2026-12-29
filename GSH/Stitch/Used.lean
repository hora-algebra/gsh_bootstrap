module

public import GSH.Stitch.Source

@[expose] public section

/-! The exact part through a completed output. -/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Mixed Mixed.Geom Avoider

variable {A M V D : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {a b i j d : Nat} {F G H : Run A} {u v : Word A} {p q : Geom.Prior}
    {T : Action A M V}
    {l r l' r' : List (Run A)}
    {t t' : Geom.Tape A M D g.d}
    {y y' : Run A → Geom.Prior → D}
    {U : Panel K u T t} {V₁ : Panel K v T t'}


namespace Slice
variable (a : Slice K u F) (b : Slice K u G)

def used (T : Action A M V) (y : Run A → Geom.Prior → D) :=
  a.left T y ++ (F.frame K u a.prior T (y F a.prior)).emit

theorem text (T : Action A M V) (y : Run A → Geom.Prior → D) :
    K.project u T y=a.used T y++a.right T y :=
  (a.panel T y).text

theorem runs (T : Action A M V) (y : Run A → Geom.Prior → D) :
    a.used T y=K.stream u T y .first (a.earlier++[F]) := by
  simp only [used,left,Control.before,Control.interval,Control.stream_append,Control.stream,
    Control.step,List.append_nil,List.append_assoc,prior]

theorem earlier_iff :
    H∈a.earlier ↔ H.Yes R u (2*K.pre) ∧ H.Before F := Control.earlier_iff a.split

theorem chain (early : F.Before G) : ∃ m, b.earlier=(a.earlier++[F])++m := by
  rcases List.append_eq_append_iff.mp (a.split.symm.trans b.split)
    with ⟨m,x,h⟩|⟨m,x,h⟩
  · cases m with
    | nil =>
      have eq := (List.cons.inj h).1
      unfold Run.Before at early
      rw [eq] at early
      exact (Nat.lt_irrefl _ early).elim
    | cons J m =>
      have eq : F=J := (List.cons.inj h).1
      exact ⟨m,by rw [x,←eq,List.append_assoc];rfl⟩
  · have hit : F∈b.earlier := b.earlier_iff.mpr ⟨a.ready.run,early⟩
    have no : F∈a.earlier := by rw [x];exact List.mem_append_left m hit
    exact (Run.Before.irrefl _ (a.earlier_iff.mp no).2).elim

end Slice
end
end GSH.Fixture

