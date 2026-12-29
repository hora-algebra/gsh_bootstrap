module

public import GSH.Periods.Complete
public import GSH.Dispatch.Interior

@[expose] public section

/-! The small-period placement test refers only to the first
non-small observation. Its index is independent of the scalar. -/
set_option autoImplicit false
namespace GSH.Periods
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
open Survey Mix.Period
variable {X : Type} {f f' : High.Line A} {j' b' q' r' len cap : Nat} {m : Int}
variable {J : Survey.Reading F X} {input : Input A M X s g}
variable {d₀ d₁ : Sample A M X s g}
open High Dispatch
variable {u₀ v₀ : Int} {h h' : High.Line A} {family : High.Family K.n}

def Short (S : Dispatch.Station K P) (f : High.Line A) (z : Int) (j : Nat) :=
  SmallBefore S.F.toFrame (High.track S.G.Z f z) j

def Stop (S : Dispatch.Station K P) (f : High.Line A) (j : Nat) :=
  j<K.n ∧ Short S f 0 j ∧ ¬Short S f 0 (j+1)

theorem translate (eq : Same 0 (S.F.lev K.n).M f h) (le : j≤K.n)
    (old : Short S f u₀ j) : Short S h v₀ j := by
  have grow := S.F.grow le (Nat.le_refl K.n)
  intro i l
  have e := High.prefix_eq (High.spec S.G.Z f u₀) (High.spec S.G.Z h v₀) le
    (fun x lo hi => eq x lo (by change x<(S.F.lev j).M at hi;omega)) (Or.inr old) (i:=i+1) l
  rw [←e]
  exact old _ l

theorem stop_eq (eq : Same 0 (S.F.lev K.n).M f h) : Stop S f j ↔ Stop S h j := by
  have rev : Same 0 (S.F.lev K.n).M h f := fun x a b => (eq x a b).symm
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,translate eq (by omega) b,fun g => c (translate rev a g)⟩,
    fun ⟨a,b,c⟩ => ⟨a,translate rev (by omega) b,fun g => c (translate eq a g)⟩⟩

theorem shape_stop (a : S.Shape f u₀ family) :
    Stop S f j ↔ family.late=true ∧ j=family.h.val := by
  have same : Same 0 (S.F.lev K.n).M f f := fun _ _ _ => rfl
  have lt := family.h.isLt
  constructor
  · rintro ⟨l,b,c⟩
    have e : family.late=true := by
      cases k : family.late
      · have all : Short S f 0 K.n := translate same (Nat.le_refl _) (a.all k)
        exact (c (fun i h => all _ (by omega))).elim
      · rfl
    refine ⟨e,?_⟩
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro k
      have s : Short S f u₀ j := translate same (by omega) b
      exact Int.not_lt_of_ge (a.large e) (s _ k)
    apply Nat.le_of_not_gt
    intro k
    have v : Short S f 0 family.h.val := translate same (by omega) a.previous
    exact c (fun _ y => v _ (by omega))
  rintro ⟨e,rfl⟩
  refine ⟨lt,translate same (by omega) a.previous,fun h => ?_⟩
  have v : Short S f u₀ (family.h.val+1) := translate same lt h
  exact Int.not_lt_of_ge (a.large e) (v _ (Nat.lt_succ_self _))

end
end GSH.Periods
