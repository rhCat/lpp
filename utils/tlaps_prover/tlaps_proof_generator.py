#!/usr/bin/env python3
"""
L++ canonical-model adapter for future TLAPS obligations.

Uses the core LPP transition relation. A generated model without a discharged
theorem is not a TLAPS proof; verification refuses zero obligations.

Usage:
    python tlaps_proof_generator.py <blueprint.json> [--output <dir>] [--verify]
    python tlaps_proof_generator.py --all [--verify]
"""

import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Optional, Tuple


def loadBlueprint(bpPath: str) -> Dict:
    """Load a blueprint JSON file."""
    with open(bpPath, 'r') as f:
        return json.load(f)


def getTerminalIds(bp: Dict) -> List[str]:
    """Get terminal state IDs (handles v0.2.0 and legacy)."""
    termStates = bp.get('terminal_states', {})
    if isinstance(termStates, dict):
        return list(termStates.keys())
    return list(termStates)


def sanitizeId(s: str) -> str:
    """Convert string to valid TLA+ identifier."""
    result = s.replace('-', '_').replace('.', '_').replace(' ', '_').replace(':', '_')
    if result and not result[0].isalpha():
        result = 'S_' + result
    return result


def generateTlapsSpec(bp: Dict, moduleName: str) -> str:
    """Use the core LPP transition relation; do not invent a state-only proof.

    This emits a model for later obligations, not a TLAPS proof certificate.
    """
    from lpp.core.validators.tla import generate_tla
    subject = dict(bp)
    subject['id'] = sanitizeId(moduleName) + '_proofs'
    return generate_tla(subject)


def proof_summary(exit_code: int, output: str, module_file: str) -> Tuple[bool, int, str]:
    """Require positive obligations proved for the named target module."""
    if exit_code != 0 or re.search(r'\b(?:obligations? failed|unproved)\b', output, re.I):
        return False, 0, f"TLAPS_FAILED: exit={exit_code}"
    summaries = list(re.finditer(
        r'File "([^"\n]+\.tla)"[^\n]*\n\[INFO\]: All (\d+) obligations? proved\.',
        output, re.I))
    if not summaries:
        return False, 0, "TLAPS_NO_TARGET_SUMMARY"
    last = summaries[-1]
    if Path(last.group(1)).name != Path(module_file).name:
        return False, 0, "TLAPS_WRONG_MODULE_SUMMARY"
    count = int(last.group(2))
    if count < 1:
        return False, 0, "TLAPS_ZERO_OBLIGATIONS"
    return True, count, f"PASSED: All {count} obligation{'s' if count != 1 else ''} proved"


def runTlaps(tlaPath: str) -> Tuple[bool, str]:
    """Run TLAPS on a TLA+ file. Returns (success, output)."""
    source = Path(tlaPath).read_text()
    if 'PROOF OMITTED' in source:
        return False, "TLAPS_OMITTED_PROOF"
    if not re.search(r"(?m)^\s*THEOREM\b", source):
        return False, "TLAPS_OBLIGATIONS_UNDEFINED: no theorem to discharge"
    try:
        # Use absolute path and run from the file's directory
        absPath = os.path.abspath(tlaPath)
        tlaDir = os.path.dirname(absPath)
        tlaFile = os.path.basename(absPath)

        result = subprocess.run(
            ['/usr/local/bin/tlapm', '--toolbox', '0', '0', tlaFile],
            capture_output=True,
            text=True,
            timeout=300,
            cwd=tlaDir
        )
        output = result.stdout + result.stderr

        success, _count, detail = proof_summary(result.returncode, output, tlaFile)
        return success, detail

    except subprocess.TimeoutExpired:
        return False, "TIMEOUT: Proof took too long"
    except FileNotFoundError:
        return False, "ERROR: TLAPS not found at /usr/local/bin/tlapm"
    except Exception as e:
        return False, f"ERROR: {str(e)}"


def processBlueprint(bpPath: str, outputDir: Optional[str] = None, verify: bool = False) -> Tuple[str, bool, str]:
    """Process a single blueprint. Returns (name, success, message)."""
    try:
        bp = loadBlueprint(bpPath)

        # Skip if not a valid blueprint
        if 'states' not in bp or 'transitions' not in bp:
            return bpPath, True, "SKIPPED: Not a state machine blueprint"

        # Skip assembly blueprints (they have 'components')
        if 'components' in bp:
            return bpPath, True, "SKIPPED: Assembly blueprint (use assembly_validator)"

        bpName = bp.get('id', Path(bpPath).stem)
        moduleName = sanitizeId(bpName)

        # Generate spec
        tlaSpec = generateTlapsSpec(bp, moduleName)

        # Determine output path
        if outputDir:
            os.makedirs(outputDir, exist_ok=True)
            tlaPath = os.path.join(outputDir, f"{moduleName}_proofs.tla")
        else:
            # Put in tla/ folder next to blueprint
            bpDir = os.path.dirname(bpPath)
            tlaDir = os.path.join(bpDir, 'tla')
            os.makedirs(tlaDir, exist_ok=True)
            tlaPath = os.path.join(tlaDir, f"{moduleName}_proofs.tla")

        # Write spec
        with open(tlaPath, 'w') as f:
            f.write(tlaSpec)

        if verify:
            success, msg = runTlaps(tlaPath)
            return bpName, success, msg
        else:
            return bpName, True, f"GENERATED (NO TLAPS THEOREM): {tlaPath}"

    except Exception as e:
        return bpPath, False, f"ERROR: {str(e)}"


def findAllBlueprints(rootDir: str = '.') -> List[str]:
    """Find all blueprint JSON files."""
    blueprints = []

    skipDirs = {'node_modules', '__pycache__', '.git', '.tlacache', 'results'}

    for root, dirs, files in os.walk(rootDir):
        # Skip certain directories
        dirs[:] = [d for d in dirs if d not in skipDirs and not d.startswith('.')]

        for f in files:
            if not f.endswith('.json'):
                continue

            fpath = os.path.join(root, f)

            # Quick check if it looks like a blueprint
            try:
                with open(fpath, 'r') as fp:
                    data = json.load(fp)
                if 'states' in data and 'transitions' in data:
                    blueprints.append(fpath)
            except:
                pass

    return blueprints


def main():
    import argparse

    parser = argparse.ArgumentParser(
        description='Generate TLAPS proofs for L++ blueprints')
    parser.add_argument('blueprint', nargs='?', help='Blueprint JSON file')
    parser.add_argument('--all', action='store_true',
                        help='Process all blueprints in current directory')
    parser.add_argument('--output', '-o', help='Output directory for TLA+ files')
    parser.add_argument('--verify', '-v', action='store_true',
                        help='Run TLAPS verification after generating')

    args = parser.parse_args()

    if args.all:
        blueprints = findAllBlueprints('.')
        print(f"Found {len(blueprints)} blueprints")
        print()

        results = {'passed': 0, 'failed': 0, 'skipped': 0, 'generated': 0}
        failures = []

        for bp in sorted(blueprints):
            name, success, msg = processBlueprint(bp, args.output, args.verify)

            if 'SKIPPED' in msg:
                results['skipped'] += 1
                status = 'SKIP'
            elif 'GENERATED' in msg:
                results['generated'] += 1
                status = 'GEN'
            elif success:
                results['passed'] += 1
                status = 'PASS'
            else:
                results['failed'] += 1
                status = 'FAIL'
                failures.append((name, msg))

            print(f"[{status}] {name}")
            if not success and 'SKIPPED' not in msg:
                print(f"       {msg}")

        print()
        print("=" * 60)
        print(f"Results: {results['passed']} passed, {results['failed']} failed, "
              f"{results['skipped']} skipped, {results['generated']} generated")

        if failures:
            print()
            print("Failures:")
            for name, msg in failures:
                print(f"  - {name}: {msg}")
            sys.exit(1)

    elif args.blueprint:
        name, success, msg = processBlueprint(args.blueprint, args.output, args.verify)
        print(f"{name}: {msg}")
        if not success:
            sys.exit(1)

    else:
        parser.print_help()
        sys.exit(1)


if __name__ == '__main__':
    main()
