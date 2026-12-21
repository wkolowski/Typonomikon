// Kolorowanie składni jak w CoqIDE 8.20 (coq.lang, coq_style.xml).
document.addEventListener("DOMContentLoaded", () => {
    const declarations = new Set("Definition Let Example SubClass Fixpoint CoFixpoint Function Conjecture Inductive CoInductive Variant Record Structure Ltac Instance Class Coercion Universe Hypothesis Hypotheses Axiom Axioms Variable Variables Parameter Parameters Context Theorem Lemma Fact Remark Corollary Proposition Property Goal".split(" "));
    const terms = new Set("forall ∀ fun match fix cofix with for end as let in if then else return".split(" "));
    const sorts = new Set(["Prop", "Set", "Type"]);
    const proofs = new Set(["Proof", "Qed", "Defined", "Admitted", "Abort", "Save"]);
    const plain = new Set(["goal", "context", "Compute", "Time", "Private"]);
    document.querySelectorAll("span.comment").forEach(el => el.style.color = "#A52A2A");
    let declaredName = null;
    for (const el of document.querySelectorAll("span.id")) {
        const word = el.textContent.trim();
        if (proofs.has(word) && !el.closest(".comment")) {
          el.style.color = "#9400D3";
          el.style.fontWeight = "bold";
          continue;
        }
        const keyword = el.title === "keyword";
        const decl = declarations.has(word);
        el.style.color = el.closest(".comment") ? "#A52A2A"
          : el === declaredName ? "#000080"
          : decl ? "#FF4500"
          : terms.has(word) ? "#006400"
          : sorts.has(word) ? "#008080"
          : plain.has(word) ? "#000000"
          : keyword ? "#9400D3" : "#000000";
        if (decl && word !== "Goal") {
          let next = el.nextSibling;
          if (next?.nodeType === 3 && !next.textContent.trim()) next = next.nextSibling;
          declaredName = next?.matches?.("span.id[title=var]") ? next : null;
        }
    }
});
