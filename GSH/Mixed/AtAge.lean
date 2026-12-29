module

public import GSH.Mixed.ReadPost

@[expose] public section

/-!
Recall of a real visit, including age zero at the current
arrival. Strict positivity of elapsed time prevents a tie at
a shortened landing. The times are measured before any change
of recent history.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

theorem CommonSite.post_exact (h : CommonSite F r w v q)
    (le : i≤q) {x : Cached p M V} (yes : F.readPost (erase w) i=some x) :
    F.readPost (erase v) i=some x := by
  obtain ⟨_,_,_,c,u,b,h₁,e,rfl⟩ := Almanac.post_valid yes
  have other := u.from_past h.same (Nat.lt_of_lt_of_le h₁ le)
  have k := ((h.raw.pick c.output).eq (e ▸ le)).symm.trans e
  have k' : i<(F.line (erase v)).bound := Nat.lt_of_le_of_lt le h.later
  exact k ▸ (Almanac.post_exact (F:=F) h.second other b (k.symm ▸ k'))

theorem CommonSite.same_entry (h : CommonSite F r w v q) (le : i≤q) :
    F.readPost (erase w) i=F.readPost (erase v) i :=
  option_eq (fun _ => ⟨h.post_exact le,h.symm.post_exact le⟩)

theorem CommonSite.same_elapsed (h : CommonSite F r w v q) (le : i≤j) (k : j≤q) :
    elapsed (F.changed w) i j=elapsed (F.changed v) i j := by
  simp only [elapsed,h.same_block (Nat.le_trans le k),h.same_block k,h.same_visit k]

def AtAge (P : Line) (i j age : Nat) :=
  (i=j ∧ age=0) ∨ (i<j ∧ Attend P i ∧ elapsed P i j=age)

namespace AtAge
variable {P : Line}

theorem strict (lt : i<k) (v : Attend P k) (endAt : k≤j) :
    elapsed P k j<elapsed P i j := by
  have le : block P k≤block P j := P.label_mono endAt
  obtain ⟨live,n,e⟩ := v
  have b : block P k=n+1 := P.visit e live
  have n₁ : block P i≤n := Nat.le_of_not_gt fun h =>
    Nat.not_le_of_lt lt (e ▸ (P.lt_label.mp h).1)
  unfold elapsed
  omega

theorem apart (a : AtAge P i j m) (b : AtAge P k j m) (lt : i<k) : False := by
  rcases a with ⟨e,_⟩|⟨u,_,ea⟩
  · rcases b with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  rcases b with ⟨e,rfl⟩|⟨z,w,eb⟩
  · have := elapsed_pos (P:=P) u
    omega
  have := strict lt w (Nat.le_of_lt z)
  omega

theorem unique (a : AtAge P i j m) (b : AtAge P k j m) : i=k :=
  Nat.le_antisymm (Nat.le_of_not_gt (b.apart a)) (Nat.le_of_not_gt (a.apart b))

end AtAge

theorem CommonSite.age_iff (h : CommonSite F r w v q) (le : i≤q) :
    AtAge (F.changed w) i q m ↔ AtAge (F.changed v) i q m := by
  simp only [AtAge,h.same_visit le,h.same_elapsed le (Nat.le_refl _)]

theorem Progression.at_age {δ : Nat}
    {good : Tape α M D d → Prop} {P : Tape α M D d → Line}
    (h : Progression good P δ) (m : Nat) :
    Arc (fun t i j => good t ∧ AtAge (P t) i j m) := by
  apply ((Arc.literal h.regular).two
    (Arc.positive.two (h.attended.left.two (h.elapsed_arc (m+1)) Prod.mk)
      (fun g z => (¬g ∧ m=0) ∨ (g ∧ z.1 ∧ z.2=m))) And).iff
  intro t i j l _
  by_cases g : good t
  · simp only [AtAge,capElapsed,g,ite_true,true_and,
      show ¬i<j ↔ i=j by omega,show ∀ k, min (m+1) k=m ↔ k=m by intros;omega]
  simp only [g,false_and]

end
end GSH.Mixed.Cold
