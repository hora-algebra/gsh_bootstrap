module

public import GSH.Mixed.Geom.CommonCut

@[expose] public section

/-! The chosen cut survives any extension through the indicated
clock horizon. Every true paired completion then supplies exactly
the same new tail at the same shifted coordinate. -/
set_option autoImplicit false
namespace GSH.Joining
open Mixed Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}

variable {x y i' j' z' : Nat}


theorem shared_tail (h : SamePast (l++w) u q) (later : headAt l<q) :
    ∃ v, u=l++v ∧ SamePast w v (q-headAt l) := by
  obtain ⟨z,p₁,p₂,e,a,high⟩ := h
  change q≤headAt z at high
  rcases List.append_eq_append_iff.mp e with ⟨m,rfl,rfl⟩|⟨m,rfl,rfl⟩
  · rw [head_advance] at high
    exact ⟨m++p₂,a.trans (List.append_assoc ..),m,p₁,p₂,rfl,rfl,
      by change q-headAt l≤headAt m;omega⟩
  rw [head_advance] at later
  omega

namespace CommonCut
variable (h : CommonCut F t l w j k)
include h

theorem persists (fin : F.Final) (next : WellFormed L u)
    (watched : Inward F t u j n) (le : 343≤n) :
    ∃ v, CommonCut F u l v j k := by
  obtain ⟨q,past,low,live,_,site,_,far⟩ := watched
  have high := h.before (q:=q) (by have := Nat.mul_le_mul_right s.δ le;omega)
  have num := concurrent fin h.whole_ok next past live site
  rw [h.whole] at past
  obtain ⟨v,e,_⟩ := shared_tail past high
  have wf := drop_prior h.prefix_ok (by rw [←e];exact next : WellFormed L (l++v))
  refine ⟨v,e,h.prefix_ok,h.size,⟨l,e,h.prefix_ok,h.size⟩,wf,?_,?_⟩
  · unfold Short
    rw [←num j (by omega),←num (j+k) (by have := h.size;omega)]
    exact h.port.early
  rw [←num j (by omega),←num (j+k) (by have := h.size;omega)]
  exact h.port.wide

theorem fixed_tail (fin : F.Final) (next : WellFormed L u)
    (watched : Inward F t u j n) (le : 343≤n) (small : L≤80*g.base)
    (pair : Common F u v j j') :
    ∃ z, CommonCut F u l z j k ∧ Viewport F v z j' k 198 445 := by
  obtain ⟨w',same⟩ := h.persists fin next watched le
  exact ⟨w',same,pair.receive fin small same.port⟩

end CommonCut
end
end GSH.Joining
