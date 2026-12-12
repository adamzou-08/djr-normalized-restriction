"""Reconstruct the single-file edition and Lake configuration."""
from verify import HERE, SRC, graph, imports, re, json, MATHLIB
modules = list(graph())
external = list(dict.fromkeys(x for m in modules for x in imports(m) if x not in modules))
lines = ["import " + x for x in external]
lines += ["", "/-!", "Normalized restriction for bounded orthonormal systems",
    "See DJR.normalized_selection for the statement in Mathlib norms,",
    "DJR.concentration for the upper tail, and DJR.conjecture_4_2 for q < p.",
    "Generated from the modules in Lean/ by assemble.py.",
    "-/", "", "set_option autoImplicit false", "set_option relaxedAutoImplicit false", ""]
for name in modules:
    src = (SRC / (name + ".lean")).read_text()
    body = re.sub(r"^import [^\n]+\n", "", src, flags=re.M)
    if name != "Audit":
        body = re.sub(r"^#print axioms [^\n]+\n", "", body, flags=re.M)
    balance = len(re.findall(r"^(?:noncomputable )?(?:section|namespace)\b",body,re.M))
    balance -= len(re.findall(r"^end\b",body,re.M))
    assert balance >= 0
    lines += ["/- " + name + ".lean -/", "section", ""] + body.strip().splitlines()
    lines += ["end"] * (1 + balance) + [""]
(HERE / "DJRStandalone.lean").write_text("\n".join(lines))
(HERE / "lakefile.toml").write_text('''name = "djrselection"
defaultTargets = ["Audit"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "''' + MATHLIB + '''"

[[lean_lib]]
name = "Audit"
srcDir = "Lean"
roots = ''' + json.dumps(modules) + '''
moreLeanArgs = ["--tstack=131072", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
''')
