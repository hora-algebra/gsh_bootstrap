module

public import GSH.Late.Phases

@[expose] public section

/-!
The two fields that can be chosen before selecting a displacement
are the record of clipped products and the certificate of the right
continuation. Both are common across the entire late band.
-/
set_option autoImplicit false
namespace GSH.Late
open GSH.High GSH.Scan GSH.Avoider
open GSH.Mix.Period GSH.Mix.Products GSH.Mix.Phases

variable {A M V : Type} {n k i m : Nat} {τ x y t : Int}
    {F : Frame n τ k} {f g u : Line A} {w b : Path}
    {j : Family n} (T : Action A M V)

theorem sleeve_exists (late : j.late=true) (period : Pure F j f) :
    ∃ c : Word A, 0<(c.length:Int) ∧ (c.length:Int)<(F.lev (j.h.val+1)).d ∧
      ∀ x, F.band j x → sleeve F j c f x := by
  obtain ⟨q,u,pq,sm,per,word⟩ := period late
  let c := cut u 0 q
  have ce : (c.length:Int)=q := by unfold c; rw [cut_len]; omega
  refine ⟨c,by omega,by omega,?_⟩
  intro x hx
  have phase := per.more (Int.dvd_trans (Int.dvd_mul_right q τ)
    (lifted late hx pq (by omega)))
  have := margin hx late
  refine ⟨u,by rw [ce];exact per,by rw [ce],?_⟩
  intro i lo hi
  unfold shift
  rw [Int.zero_add,word _ (by omega) (by omega),Int.add_comm x,phase]

variable {H : Frame n (product m) k} {Z : Markers A H}

theorem coherent (small : GSH.Mix.Small (fun _ : M => True) m)
    (late : j.late=true) (a : Track Z f t w)
    (far : (H.lev (j.h.val+1)).B≤3*(w (j.h.val+1)).raw)
    (period : Pure H j f) (hx : H.band j x) (hy : H.band j y) :
    record T j f w x=record T j f w y := by
  funext i
  have mx := margin hx late
  have my := margin hy late
  unfold record
  rcases endpoint late a far hx hy i.val with ⟨eq,lo⟩|⟨left,right⟩ <;>
    rcases endpoint late a far hx hy (i.val+1) with ⟨e,h⟩|⟨l,r⟩
  · rw [eq,e]
  · rw [l,r,←eq]
    by_cases before : x≤y
    · rw [stable T small late hx hy lo period before]
    rw [stable T small late hy hx lo period (by omega)]
  · rw [left,right,←e]
    unfold block
    rw [cut_empty (show point n w x (i.val+1)≤x by omega),
       cut_empty (show point n w x (i.val+1)≤y by omega)]
  · rw [left,right,l,r]
    unfold block
    rw [cut_empty (Int.le_refl x),cut_empty (Int.le_refl y)]

theorem records (small : GSH.Mix.Small (fun _ : M => True) m)
    (late : j.late=true) (a : Track Z f t w)
    (far : (H.lev (j.h.val+1)).B≤3*(w (j.h.val+1)).raw)
    (period : Pure H j f) :
    ∃ d, ∀ x, H.band j x → record T j f w x=d := by
  by_cases ex : ∃ x, H.band j x
  · obtain ⟨x,hx⟩ := ex
    exact ⟨_,fun _ hy => coherent T small late a far period hy hx⟩
  exact ⟨fun _ => (T.unit,false),fun _ hi => False.elim (ex ⟨_,hi⟩)⟩

end GSH.Late
