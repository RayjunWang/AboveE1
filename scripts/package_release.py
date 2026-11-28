"""Package the locally proved Lean project and its checked standalone proof files."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import zipfile

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT.parent / 'hypersmooth-counterexamples-lean-github.zip'
COMPARISON_KEYS = (
    'fullShiftHierarchy', 'residualDecompositionAndBounds', 'shiftBenchmarkComparisons',
    'stabilize_displacements', 'stabilized_displacements_rank', 'finite_alphabet_separation',
    'periodRankReduction', 'freeReplacement', 'missingPlaneReduction', 'residualPolygonEmbedding',
    'cantorProductToBinary', 'binaryProductToResidual', 'commonFutureBenchmarkBounds',
    'quadrantOtherBenchmarks', 'hypersmooth_of_planar_observations',
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def comparison_status(metadata, key, target_id, source_hash):
    verdict_path = metadata / (key + '.verdict.json')
    attempt_path = metadata / (key + '.attempt.json')
    verdict = json.loads(verdict_path.read_bytes()) if verdict_path.is_file() else {}
    attempt = json.loads(attempt_path.read_bytes()) if attempt_path.is_file() else {}
    return {
        'theorem_id': target_id,
        'submission_id': verdict.get('id'),
        'status': verdict.get('status', 'not submitted'),
        'error_message': verdict.get('error_message'),
        'submitted_sha256': attempt.get('sha256'),
        'locally_compiled_sha256': source_hash,
    }


def record_reduced_proof(metadata, key, label, direct_status, payloads):
    accepted_paths = list(metadata.glob(key + '.reduced.*.accepted.json'))
    if len(accepted_paths) > 1:
        raise RuntimeError(f'{label} has more than one accepted compact proof')
    if accepted_paths:
        accepted = json.loads(accepted_paths[0].read_bytes())
        path = metadata / accepted['source_filename']
        proof = path.read_bytes()
        assert accepted['source_readback_matches'] and accepted['sha256'] == digest(proof)
        assert accepted['theorem_id'] == direct_status['theorem_id']
        relative = f'Prove2Me/{label}.reduced.lean'
        payloads[relative] = proof
        (ROOT / relative).write_bytes(proof)
        accepted['accepted_proof'] = relative
        accepted['standalone_submission'] = direct_status
        del accepted['source_filename']
        return accepted
    candidates = []
    for path in metadata.glob(key + '.reduced.*.verdict.json'):
        prefix = path.name.removesuffix('.verdict.json')
        variant = comparison_status(metadata, prefix, direct_status['theorem_id'],
                                    direct_status['locally_compiled_sha256'])
        variant['locally_compiled_sha256'] = variant['submitted_sha256']
        started = (metadata / (prefix + '.attempt.json')).stat().st_mtime_ns
        candidates.append((started, variant))
    if candidates:
        newest = max(candidates, key=lambda item: item[0])[1]
        if newest['status'] == 'ACCEPTED':
            raise RuntimeError(f'{label} still needs a verified compact proof read-back')
        newest['standalone_submission'] = direct_status
        return newest
    return direct_status


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--require-acceptance', action='store_true',
                        help='require a verified Prove2Me acceptance for every bundled proof')
    args = parser.parse_args()
    payloads = {}
    for relative in ('README.md', 'LICENSE', '.gitattributes', '.gitignore',
                     '.github/workflows/lean.yml', 'lakefile.lean', 'lake-manifest.json',
                     'lean-toolchain', 'HypersmoothCounterexamples.lean', 'scripts/Audit.lean',
                     'scripts/audit_obstruction.lean', 'scripts/prepare_upload.py',
                     'scripts/extract_module_info.lean', 'scripts/package_release.py',
                     'metadata/comparisons/live-proof-targets.json'):
        payloads[relative] = (ROOT / relative).read_bytes()
    for folder in ('Definitions', 'HypersmoothProof'):
        for file in sorted((ROOT / folder).glob('*.lean')):
            payloads[file.relative_to(ROOT).as_posix()] = file.read_bytes()
    labels = {'TheoremA': 'theoremA', 'TheoremB': 'theoremB'}
    labels.update({f'Comparison_{key}': key for key in COMPARISON_KEYS})
    doc_names = [
        'counterexamples-to-hypersmoothness.tex', 'counterexamples-to-hypersmoothness-comparisons.tex',
        'prove2me-targets.json', 'ramsey-and-fusion.md', 'mission-description.md',
        'explanation-parametrizedRamseyReading.md', 'explanation-cantorToCountableCollapse.md',
        'readback-shifts.md', 'readback-smooth.md', 'readback-theoremA.md', 'readback-theoremB.md',
        *(f'explanation-{key}.md' for key in labels.values()),
    ]
    for name in doc_names:
        relative = 'docs/' + name
        payloads[relative] = (ROOT / relative).read_bytes()
    receipts = {}
    public = ROOT / 'Prove2Me'
    public.mkdir(exist_ok=True)
    for label, key in labels.items():
        audit_file = ROOT / 'upload' / (label + '.manifest.json')
        audit = json.loads(audit_file.read_bytes())
        source = (ROOT / audit['solution']).read_bytes()
        assert audit['compiled_sha256'] == audit['sha256'] == digest(source)
        assert audit['exact_target_type'] and audit['standard_axioms_only']
        for module in audit['modules']:
            module_path = module['path']
            payloads[module_path] = (ROOT / module_path).read_bytes()
            assert digest(payloads[module_path]) == module['source_sha256']
        if key in COMPARISON_KEYS:
            metadata = ROOT / 'metadata' / 'comparisons' / 'proofs'
            receipt = metadata / (key + '.accepted.json')
            seen = metadata / (key + '.verdict.json')
        else:
            receipt = ROOT / 'metadata' / (label + '.accepted.json')
            seen = ROOT / 'metadata' / (label + '.verdict.json')
        if receipt.is_file():
            accepted = json.loads(receipt.read_bytes())
            assert accepted['source_readback_matches'] and accepted['sha256'] == digest(source)
            receipts[label] = accepted
            audit['target_id'] = accepted['theorem_id']
        else:
            verdict = json.loads(seen.read_bytes()) if seen.is_file() else {}
            status = verdict.get('status', 'not submitted')
            if key not in COMPARISON_KEYS:
                raise RuntimeError(f'{label} has no verified acceptance record ({status})')
            if status == 'ACCEPTED':
                raise RuntimeError(f'{label} still needs a verified proof read-back')
            direct_status = comparison_status(metadata, key, audit['target_id'], digest(source))
            current = record_reduced_proof(metadata, key, label, direct_status, payloads)
            if args.require_acceptance and current['status'] != 'ACCEPTED':
                raise RuntimeError(f'{label} has no verified acceptance record ({current["status"]})')
            receipts[label] = current
        audit['solution'] = 'Prove2Me/' + label + '.lean'
        public_audit = (json.dumps(audit, indent=2) + '\n').encode()
        for name, data in ((label + '.lean', source), (label + '.manifest.json', public_audit)):
            payloads['Prove2Me/' + name] = data
            (public / name).write_bytes(data)
    assert digest(payloads['docs/counterexamples-to-hypersmoothness.tex']) == (
        '03093bc96808d915a59451a3d40499e92916b9ae136e5309dcc9065b86a4a603')
    assert digest(payloads['docs/counterexamples-to-hypersmoothness-comparisons.tex']) == (
        'a83c13a3538b05982d91af4711e5f620bd38c3c00ae82b3588c538f47f6d2ad0')
    payloads['Prove2Me/verification.json'] = (json.dumps(receipts, indent=2) + '\n').encode()
    (public / 'verification.json').write_bytes(payloads['Prove2Me/verification.json'])
    manifest = [{'path': path, 'bytes': len(data), 'sha256': digest(data)}
                for path, data in sorted(payloads.items())]
    payloads['docs/source-manifest.json'] = (json.dumps(manifest, indent=2) + '\n').encode()
    staged = DEST.with_suffix('.zip.tmp')
    with zipfile.ZipFile(staged, 'w', compression=zipfile.ZIP_DEFLATED) as archive:
        for path, data in sorted(payloads.items()):
            archive.writestr(ROOT.name + '/' + path, data)
    with zipfile.ZipFile(staged) as archive:
        assert archive.testzip() is None
        for row in manifest:
            assert digest(archive.read(ROOT.name + '/' + row['path'])) == row['sha256']
    os.replace(staged, DEST)
    archive_digest = digest(DEST.read_bytes())
    DEST.with_suffix('.zip.sha256').write_text(f'{archive_digest}  {DEST.name}\n', encoding='ascii')
    print(DEST, len(payloads), archive_digest)


if __name__ == '__main__':
    main()
