module

public import GSH.Mixed.Geom.LeftStrip

@[expose] public section

/-!
Literal two-arm spelling and raw origin of the physical join
inside the fully projected word. The two exterior guards are
used independently. Their widths need not be identical. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {a b n d m x₂ n₂ d₂ m₂ : Nat} {B : Group α} {q : List (Group α)}
  {l r : List (Run α)} {y : Run α → Prior → D}

namespace HighJoin
variable (h : HighJoin K w l r B q a b)
include h

theorem previous (mem : F∈l) : F.stop R<a+2*g.d := by
  have order := K.runs_sorted w
  have inside : F∈K.runs w := by
    rw [h.order];exact List.mem_append_left _ (List.mem_append_left _ mem)
  rw [h.order] at order
  have earlier := (List.pairwise_append.mp (List.pairwise_append.mp order).1).2.2 F mem B.run
    List.mem_cons_self
  have := K.wide
  have := g.positive
  have := ((K.mem_runs w).mp inside).ordered_aligned h.list.good.1 (by omega)
    (by omega) earlier
  have := h.list.good.bounds
  have := h.first
  omega

theorem protect_left (bare : Bare R w d a m) (short : m+2*g.d≤g.period)
    (bounded : d+g.d+m*g.d≤n) (inward : n≤a) :
    SameEnd R l n := by
  intro F mem reach
  have inside : F∈K.runs w := by
    rw [h.order];exact List.mem_append_left _ (List.mem_append_left _ mem)
  have := K.wide
  have := g.positive
  exact Nat.lt_of_lt_of_le (bare.near_end ((K.mem_runs w).mp inside) (by omega)
    (Nat.le_of_lt (h.previous mem)) (by omega)) short

theorem projected_left (bare : Bare R w d a m) (short : m+2*g.d≤g.period)
    (bounded : d+g.d+m*g.d≤n) (inward : n≤a)
    (T : Action α M V) (y : Run α → Prior → D) :
    ∃ u, Tape.letters (K.interval w T y .first l a)=u++part w n a := by
  have valid := K.run_valid w
  rw [h.order] at valid
  exact (h.protect_left bare short bounded inward).letters valid.split.1.split.1
    (Nat.zero_le _) inward (Nat.le_trans h.enter (Nat.le_of_eq h.first)) T y

theorem spelling (left : Bare R w d a m) (short : m+2*g.d≤g.period)
    (bounded : d+g.d+m*g.d≤n) (inward : n≤a)
    (right : Bare R w b d₂ m₂) (short₂ : m₂+2*g.d≤g.period)
    (bounded₂ : n₂+g.d+m₂*g.d≤d₂) (inward₂ : b+1502*g.base*g.d≤n₂)
    (live : n₂≤w.length) (T : Action α M V) (y : Run α → Prior → D) :
    ∃ u v, Tape.letters (K.project w T y)=u++part w n a++part w b n₂++v ∧
      Join.contact K w l a=u.length+((a-n:Nat):Int) := by
  obtain ⟨u,e⟩ := h.projected_left left short bounded inward T y
  obtain ⟨v,e'⟩ := h.projected right short₂ bounded₂ inward₂ live T y
  have fit := Nat.le_trans h.join.length (show b≤w.length by omega)
  refine ⟨u,v,by rw [e',e],?_⟩
  rw [←h.contact T y,Tape.headAt,e,List.length_append,part_length w fit,Int.natCast_add]

end HighJoin
end
end GSH.Mixed.Geom
