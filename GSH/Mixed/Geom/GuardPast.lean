module

public import GSH.Mixed.Geom.SpliceHigh

@[expose] public section

/-! Extension past a seen right guard leaves a whole common
ordered prefix. A possible partly seen support must begin
beyond the chosen intermediate point, by the raw power bound. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}
variable {U₀ Z₀ : Panel K w T A.text} {θ : Nat}
open GSH.Recall
variable {W : Cold.Almanac T R s C L D}
  {w' : Word α} {y' : Run α → Prior → D} {A' : Timeline T R s C L D}
  {k d e p₀ origin beginAt : Nat}


theorem Bare.retained (bare : Bare R w a b k) (last : b≤w.length)
    (beginAt : a≤c) (room : c+k*g.d+2*g.d≤d) (endAt : d≤b)
    (K : Control R) (T : Action α M V) (y : Run α → Prior → D) :
    ∃ rest, K.project w T y =
      K.interval w T y .first (K.closedRuns w d) (max c (K.next w .first (K.closedRuns w d)).out)
        ++ rest := by
  let z := max c (K.next w .first (K.closedRuns w d)).out
  have first : (K.next w .first (K.closedRuns w d)).out≤z := Nat.le_max_right .. 
  obtain ⟨tail,pos,late⟩ := K.closed_prefix w d
  cases tail with
  | nil =>
    have through : z≤w.length := by
      have := K.closed_cut w d
      unfold z
      omega
    rw [List.append_nil] at pos
    exact ⟨plain (part w z w.length),by
      rw [Control.project,pos];exact Control.interval_snoc T y first through⟩
  | cons F tail =>
    obtain ⟨U,here,eq⟩ := Panel.at_list (T:=T) (y:=y) rfl pos
    have on : z≤U.first := by
      have lo := late F List.mem_cons_self
      rw [←eq] at lo
      have := K.wide
      have := g.positive
      have := bare.overlap U.ok.run (by omega)
      have := U.ok.run.offset
      have := U.enter
      have prior : (K.next w .first (K.closedRuns w d)).out≤U.first := by
        rw [←here.fromPrior]
        exact U.ok.early.1
      unfold z
      omega
    have e : U.left=K.interval w T y .first (K.closedRuns w d) U.first := by
      rw [here.preceding,Control.before,Panel.first,here.fromPrior]
    refine ⟨plain (part w z U.first)++U.frame.emit++U.rest,?_⟩
    refine U.text.trans ?_
    rw [e,Control.interval_snoc T y first on,List.append_assoc,List.append_assoc,List.append_assoc]
    rfl

theorem Control.retained (K : Control R) :
    K.coord w d+K.loss w .first (K.closedRuns w d)≤d := by
  obtain ⟨tail,eq,_⟩ := K.closed_prefix w d
  apply Control.coord_prefix _ eq
  intro F mem late
  obtain ⟨yes,endAt⟩ := (K.closed_mem w d).mp mem
  have := g.positive
  have := K.wide
  have := yes.inner (by omega)
  have := yes.support.right
  omega

end
end GSH.Mixed.Geom
