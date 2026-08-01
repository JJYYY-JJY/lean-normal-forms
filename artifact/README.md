# Kannan--Bachem Artifact

From the repository root, verify the complete Lean artifact with:

```sh
lake exe cache get
scripts/verify.sh
```

The container runs the same no-argument verification command:

```sh
docker build --no-cache -f artifact/Dockerfile -t lean-normal-forms:0.2.0-dev .
docker run --rm lean-normal-forms:0.2.0-dev
```
