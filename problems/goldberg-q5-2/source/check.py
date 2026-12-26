"""Check the pinned Lean build, theorem reports and optionally a fresh kernel replay."""
import argparse
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Quot.sound"}
# The internal club construction and its wrappers inherit the pinned
# library’s metatheoretic Classical.choice. All older endpoints remain unchanged.
INTERNAL_CLUB_TARGETS = {
    "Goldberg.Internal.omegaClub_intersection",
    "Goldberg.Internal.omegaClub_sample",
    "Goldberg.Internal.omegaClub_pair",
    "Goldberg.Internal.presentation_proper",
    "Goldberg.Internal.data_of_frameData",
    "Goldberg.Internal.question_of_frameData",
}


# New Scott/quotient endpoints, never a general relaxation of ALLOWED.
# exactQuotient_exists stays on the original, stricter two-axiom allowlist.
SCOTT_QUOTIENT_TARGETS = {
    "Goldberg.Internal.critical_regular",
    "Goldberg.Internal.no_failureFrom_of_tailClosed",
    "Goldberg.Internal.common_joint_closure",
    "Goldberg.Internal.calibrated_supply_of_tailClosed",
    "Goldberg.Internal.uniform_small_parameters",
    "Goldberg.Internal.common_scott_theta_unbounded",
    "Goldberg.Internal.no_quotient_bad",
    "Goldberg.Internal.quotientScott_tailClosed",
    "Goldberg.Internal.quotient_common_theta",
}


# Endpoint-specific permission for the completed reflection and regularity proof.
ANSWER_TARGETS = {
    "Goldberg.Internal.ordinary_of_rankBerkeley",
    "Goldberg.Internal.no_onto_product_of_small_sections",
    "Goldberg.Internal.asc_product_onto_of_short_cofinality",
    "Goldberg.Internal.asc_successor_cofinality_bound",
    "Goldberg.Internal.unbounded_regulars_of_rankBerkeley",
    "Goldberg.Internal.direct_frame_from_smap",
    "Goldberg.Internal.atomic_of_closed_smap",
    "Goldberg.Internal.answer_of_closedRepresentative",
    "Goldberg.Internal.eventual_of_uniform_closed",
    "Goldberg.Internal.uniformClosed_of_rankBerkeley",
    "Goldberg.Internal.eventual_answer_of_rankBerkeley",
    "Goldberg.Internal.eventual_of_rankBerkeley",
    "Goldberg.Internal.question_of_ordinary_rankBerkeley",
    "Goldberg.Internal.question_of_rankBerkeley",
    "Goldberg.Internal.question_5_1",
}


def run(*cmd, capture=False):
    print("+", *cmd, flush=True)
    result = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE if capture else None,
                            stderr=subprocess.STDOUT, encoding="utf-8", check=False)
    if capture:
        print(result.stdout, end="")
    result.check_returncode()
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="run leanchecker --fresh")
    args = parser.parse_args()
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if "version " + version + "," not in run("lean", "--version", capture=True):
        raise SystemExit("Wrong Lean version")
    targets = re.findall(r"^#print axioms (\S+)$", (ROOT / "Audit.lean").read_text(
        encoding="utf-8"), flags=re.MULTILINE)
    required = {"Goldberg.Internal.question_of_data", "Goldberg.Internal.exactQuotient_exists"}
    required |= SCOTT_QUOTIENT_TARGETS | ANSWER_TARGETS
    if len(targets) != len(set(targets)) or not required.issubset(targets):
        raise SystemExit("Review the theorem list in Audit.lean")
    for f in [ROOT / "Goldberg.lean", *sorted((ROOT / "Goldberg").glob("*.lean"))]:
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",
                     f.read_text(encoding="utf-8")):
            raise SystemExit(f"Review proof source {f.name}")
    run("lake", "build")
    reports = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean", capture=True)
    for name in targets:
        if f"'{name}' does not depend on any axioms" in reports:
            continue
        report = re.search(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", reports)
        if not report:
            raise SystemExit(f"Missing audit for {name}")
        allowed = ALLOWED | ({"Classical.choice"} if name in (INTERNAL_CLUB_TARGETS | SCOTT_QUOTIENT_TARGETS | ANSWER_TARGETS) else set())
        extra = {s.strip() for s in report[1].split(",")} - allowed
        if extra:
            raise SystemExit(f"Unexpected axioms for {name}: {extra}")
    print(f"Audited {len(targets)} declarations. See the final question_5_1 and its internal rank Berkeley input.")
    if args.replay:
        run("lake", "env", "leanchecker", "--fresh", "Goldberg")


if __name__ == "__main__":
    main()
