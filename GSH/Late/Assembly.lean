module

public import GSH.Late.Merge
public import GSH.Late.Coherent

@[expose] public section

/-!
Assemble the unilateral late trial. No separate collar test by the
right is needed here. On an intended agreement the suffix itself
enforces the hypothesis of every universal left test.
-/
set_option autoImplicit false
namespace GSH.Late
open GSH.High GSH.Scan GSH.Avoider
open GSH.Mix.Phases
variable {A M V : Type} {n k m : Nat} {τ x y : Int}
    {F : Frame n τ k} {f g : Line A} {j : Family n} {c : Word A}

theorem inherited (collar : sleeve F j c f x)
    (same : Aligned f g x y 0 (30*F.N)) : sleeve F j c g y := by
  obtain ⟨u,p,eq,ok⟩ := collar
  have := F.level (i:=j.h.val+1) j.h.isLt
  have := RowBounds.low_room F j
  refine ⟨u,p,eq,?_⟩
  intro i lo hi
  exact (same i lo (by omega)).symm.trans (ok i lo hi)

theorem supply (T : Action A M V) (small : GSH.Mix.Small (fun _ : M => True) m)
    {H : Frame n (product m) k} (Z : Markers A H) :
    Nonempty (High.Late T Z (Data n M)) := by
  refine ⟨passed T H Z,?_⟩
  intro j f t w late actual early far
  have period : Pure H j f := fun _ => band actual j.h.isLt far
  obtain ⟨c,pq,short,all⟩ := sleeve_exists late period
  obtain ⟨d,sameD⟩ := records T small late actual far period
  refine ⟨period,c,d,short,?_⟩
  intro x hx
  have go := above late hx far
  have eq := sameD x hx
  refine ⟨use T late hx actual early go pq (all x hx) eq,?_⟩
  intro g u y b r hy trial check caps same minR maxR
  obtain ⟨post,recorded⟩ := check g y u b hy trial rfl (inherited (all _ hx) same)
  exact agree T late hx hy actual trial go post caps same (eq.trans recorded.symm) minR maxR

end GSH.Late

namespace GSH.High

theorem hasLate {A M V : Type} (T : Avoider.Action A M V) (n : Nat) (l : List M)
    (all : ∀ x, x∈l) : HasLate T n l.length := by
  refine ⟨GSH.Late.Data n M,⟨fun _ => (T.unit,false)⟩,GSH.Late.listed ⟨l,all⟩ n,?_⟩
  intro k F Z
  exact GSH.Late.supply T ⟨l,Nat.le_refl _,fun x _ => all x⟩ Z

end GSH.High
